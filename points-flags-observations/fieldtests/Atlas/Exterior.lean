import Atlas.Projective
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Plane coordinates and the action on exterior powers -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Atlas

section Compound

open Matrix
variable {I : Type*} [Fintype I] [LinearOrder I]
/-- Coordinate indices of the exterior representation. -/
abbrev Grade (I : Type*) (n : ℕ) := ↥(powersetCard I n)

def compound (n : ℕ) (A : Square I) : Square (Grade I n) :=
  LinearMap.toMatrix ((Pi.basisFun ℝ I).exteriorPower n)
    ((Pi.basisFun ℝ I).exteriorPower n) (exteriorPower.map n A.mulVecLin)

theorem compound_mul (n : ℕ) (A B : Square I) :
    compound n (A*B) = compound n A * compound n B := by
  unfold compound
  rw [mulVecLin_mul,exteriorPower.map_comp,LinearMap.toMatrix_comp _
    ((Pi.basisFun ℝ I).exteriorPower n)]

theorem compound_one (n : ℕ) : compound n (1 : Square I) = 1 := by
  unfold compound
  rw [mulVecLin_one,exteriorPower.map_id,LinearMap.toMatrix_id]

/-- Multiplicativity includes inverses, without choosing coherent signs
on the projective group. -/
def exterior (n : ℕ) (P : Basis I) : Basis (Grade I n) :=
  ⟨compound n P.val,compound n (P⁻¹ : Basis I).val,
    by rw [← compound_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,compound_one],
    by rw [← compound_mul,← Units.val_mul,inv_mul_cancel,Units.val_one,compound_one]⟩

theorem coefficient (n : ℕ) (A : Square I) (s t : Grade I n) :
    compound n A s t = det (Matrix.of fun i j =>
      A (powersetCard.ofFinEmbEquiv.symm s j) (powersetCard.ofFinEmbEquiv.symm t i)) := by
  rw [compound,LinearMap.toMatrix_apply,exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family,exteriorPower.basis_repr_apply,
    exteriorPower.ιMulti_family,exteriorPower.ιMultiDual_apply_ιMulti]
  simp [Module.Basis.coord_apply,Pi.basisFun_repr,mulVec_single]

end Compound

section Bounded

open Matrix
variable {I : Type*} [Fintype I] [LinearOrder I]
theorem det_box {n : ℕ} {A : Square (Fin n)} {b : ℝ} (h : Bound A b) :
    |A.det| ≤ n.factorial * b^n := by
  rw [det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), b^n := by
      apply Finset.sum_le_sum
      intro σ _
      have he : |((Equiv.Perm.sign σ).val : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
      rw [abs_mul,he,one_mul,Finset.abs_prod]
      simpa using Finset.prod_le_prod (s := Finset.univ)
        (f := fun i => |A (σ i) i|) (g := fun _ => b)
        (fun i _ => abs_nonneg _) (fun i _ => h _ _)
    _ = _ := by simp [Fintype.card_perm]

theorem Bound.compound {b : ℝ} {A : Square I} (h : Bound A b) (n : ℕ) :
    Bound (Atlas.compound n A) (n.factorial * b^n) := by
  intro s t
  rw [coefficient]
  apply det_box
  intro i j
  exact h _ _

theorem Fits.exterior {b : ℝ} {P Q : Basis I} (h : Fits b P Q) (n : ℕ) :
    Fits (n.factorial * b^n) (Atlas.exterior n P) (Atlas.exterior n Q) := by
  have step (U V : Basis I) : (((Atlas.exterior n U)⁻¹ * Atlas.exterior n V).val) =
      compound n (U⁻¹ * V).val := by
    rw [Units.val_mul,Units.val_mul,compound_mul]
    rfl
  rw [Fits,step,step]
  exact ⟨h.1.compound n,h.2.compound n⟩

end Bounded

section Plane

open Matrix
variable {I : Type*} [Fintype I] [LinearOrder I]
variable {n : ℕ} {s : Grade I n}

/-- Preservation of the coordinate plane spanned by the columns in s. -/
def Preserves (s : Grade I n) (A : Square I) : Prop :=
  ∀ i ∉ s, ∀ j ∈ s, A i j = 0

theorem Preserves.minor {A : Square I} (h : Preserves s A)
    (t : Grade I n) (ht : t ≠ s) : compound n A t s = 0 := by
  obtain ⟨a,ha,ha'⟩ := (powersetCard.exists_mem_notMem_iff_ne t s).mp ht
  obtain ⟨j,rfl⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t a).mpr ha
  rw [coefficient]
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  exact h _ ha' _ ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨i,rfl⟩)

theorem Preserves.line {A : Square I} (h : Preserves s A) :
    (compound n A).col s = Pi.single s (compound n A s s) := by
  funext t
  by_cases ht : t = s
  · subst t
    rw [Pi.single_eq_same]
    rfl
  rw [Pi.single_eq_of_ne ht]
  exact h.minor t ht

def plucker (P : Basis I) (s : Grade I n) : Grade I n → ℝ :=
  (compound n P.val).col s

theorem plucker_ne (P : Basis I) (s : Grade I n) : plucker P s ≠ 0 := by
  intro h
  apply one_ne_zero (α := ℝ)
  have he : Pi.single s (1:ℝ) = (0 : Grade I n → ℝ) := by
    apply mulVec_injective_of_isUnit (exterior n P).isUnit
    rw [mulVec_single_one,mulVec_zero]
    exact h
  simpa using congrFun he s

def normal (P : Basis I) (s : Grade I n) := ‖plucker P s‖⁻¹ • plucker P s

theorem normal_unit (P : Basis I) (s : Grade I n) : ‖normal P s‖ = 1 := by
  have he := norm_pos_iff.mpr (plucker_ne P s)
  rw [normal,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ he.ne']

/-- A block-triangular change of frame gives exactly projective
equivariance, regardless of orientation and determinant. -/
theorem normal_action {P U V : Basis I}
    (hp : Preserves s (V⁻¹ * P * U : Basis I).val) :
    ∃ t : ℝ, compound n P.val *ᵥ normal U s = t • normal V s := by
  let D := (V⁻¹ * P * U : Basis I).val
  let a := compound n D s s
  have he : compound n P.val *ᵥ plucker U s = a • plucker V s := by
    have he' : P.val * U.val = V.val * D := by
      unfold D
      rw [← Units.val_mul,← Units.val_mul,← mul_assoc,mul_inv_cancel_left]
    change (compound n P.val * compound n U.val).col s = _
    rw [← compound_mul,he',compound_mul]
    change compound n V.val *ᵥ (compound n D).col s = _
    rw [hp.line,mulVec_single]
    funext i
    exact mul_comm _ _
  refine ⟨‖plucker U s‖⁻¹ * a * ‖plucker V s‖,?_⟩
  have hv := norm_pos_iff.mpr (plucker_ne V s)
  rw [normal,normal,mulVec_smul,he,smul_smul,smul_smul,mul_assoc _ ‖plucker V s‖,
    mul_inv_cancel₀ hv.ne',mul_one]

end Plane

section Frame

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

open Matrix

variable {A Y I G : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MetricSpace Y]
    [Fintype I] [LinearOrder I] [Group G] [MulAction G Y] {g : G → Basis I}
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y}
    {L : A → G} {n : ℕ} {s : Grade I n} {F : Y → Basis I}
/-- A single Grassmannian reading in an arbitrary frame. A change
within the plane only rescales the column of minors.
Use the indicated order of multiplication in the zero-block test. -/
structure Plane (p : Measure A) (L : A → G) (g : G → Basis I)
    (F : Y → Basis I) (s : Grade I n) : Prop where
  block : ∀ P y, Preserves s ((F (P • y))⁻¹ * g P * F y : Basis I).val
  regular : ∀ i j, Continuous fun y => normal (F y) s i * normal (F y) s j
  irreducible : ∀ W : Submodule ℝ (Grade I n → ℝ),
    (∀ᵐ a ∂p, ∀ u ∈ W, compound n (g (L a)).val *ᵥ u ∈ W) → W = ⊥ ∨ W = ⊤

theorem Plane.ray (h : Plane p L g F s) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) :
    Ray g ((iid p).map v) (fun x => normal (F x) s) := by
  have hu := fun y => normal_unit (F y) s
  have hm := full_of_irreducible _ h.irreducible hu
  refine ⟨hu,regular_minor h.regular,hm.spans hv ?_,fun P => exterior n (g P),
    n.factorial * (2:ℝ)^n,by positivity,
    fun P y => normal_action (h.block P y),fun _ _ h' => h'.exterior n⟩
  filter_upwards [he] with w hw
  rw [hw]
  exact normal_action (h.block _ _)

variable [CompactSpace Y] [Nonempty Y]

/-- From plane coordinates and ordinary exterior irreducibility to
deterministic readings. The frame map F itself can be discontinuous. -/
theorem flags {R : Type*} {k : R → ℕ} (S : ∀ r, Grade I (k r))
    (hf : ∀ r, Plane p L g F (S r))
    (hs : ∀ x y : Y, (∀ r i j,
      normal (F x) (S r) i * normal (F x) (S r) j =
      normal (F y) (S r) i * normal (F y) (S r) j) → x = y)
    (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) :
    Transfer g ((iid p).map v) := by
  letI : ∀ r, Nonempty (Grade I (k r)) := fun r => ⟨S r⟩
  refine projective (J := fun r => Grade I (k r))
    (fun r x => normal (F x) (S r)) (fun r => (hf r).ray hv he) ?_
  intro y z hne
  by_contra! h
  apply hne
  apply hs
  intro r
  exact same_line (normal_unit _ _) (normal_unit _ _) (h r)

end Frame

end LocalTest.Masked.Atlas
end
