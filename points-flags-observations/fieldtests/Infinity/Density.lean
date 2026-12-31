import Infinity.Bridge
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A polynomial criterion for irreducibility using the support of the step law -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Infinity
open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

section Density

open MeasureTheory
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Type*} [MeasurableSpace A] {p : Measure A} {M : A → Square I}
    {k : ℕ} {R : Square I → Square J}

abbrev Poly (I : Type*) := MvPolynomial (I × I) ℝ

def unflat (x : I × I → ℝ) : Square I := Matrix.of fun i j => x (i,j)

def scale (B : Square I) : ℝ := (B.det ^ ((Fintype.card I : ℝ)⁻¹))⁻¹

/-- One can use any set of unnormalized matrices. The density
assumption tests only words of positive determinant after rescaling. -/
def DenseSL (T : Set (Square I)) : Prop :=
  ∀ f : Poly I,
    (∀ w : List (Square I), (∀ a ∈ w, a ∈ T) → 0 < w.prod.det →
      MvPolynomial.eval (flat (scale w.prod • w.prod)) f = 0) →
    ∀ B : Square I, B.det = 1 → MvPolynomial.eval (flat B) f = 0

def essential (p : Measure A) (M : A → Square I) :=
  {B : Square I | flat B ∈ (p.map (flat ∘ M)).support}

theorem determinant_one [Nonempty I] (B : Square I) (hb : 0 < B.det) :
    (scale B • B).det = 1 := by
  rw [det_smul,scale,inv_pow,Real.rpow_inv_natCast_pow hb.le Fintype.card_ne_zero,
    inv_mul_cancel₀ hb.ne']

/-- A homogeneous identity on SL extends to all real matrices, also to
the singular matrices used to isolate individual exterior entries. -/
theorem on_all [Nonempty I] (f : Poly I)
    (he : ∀ B : Square I, B.det = 1 → MvPolynomial.eval (flat B) f = 0)
    (hh : ∀ (b : ℝ) (B : Square I), MvPolynomial.eval (flat (b • B)) f =
      b^k * MvPolynomial.eval (flat B) f) (C : Square I) :
    MvPolynomial.eval (flat C) f = 0 := by
  have hp (B : Square I) (hb : 0 < B.det) : MvPolynomial.eval (flat B) f = 0 := by
    have h := he _ (determinant_one B hb)
    rw [hh] at h
    have hpos : 0 < scale B := inv_pos.mpr (Real.rpow_pos_of_pos hb _)
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hpos.ne')
  have hu : Continuous (unflat (I := I)) :=
    continuous_matrix fun i j => continuous_apply (i,j)
  have h₁ : 0 < (unflat (flat (1 : Square I))).det := by
    change 0 < (1 : Square I).det
    rw [det_one]
    exact zero_lt_one
  have hn : (fun z => MvPolynomial.eval z f) =ᶠ[𝓝 (flat (1 : Square I))] (fun _ => 0) := by
    filter_upwards [hu.matrix_det.continuousAt.eventually (lt_mem_nhds h₁)] with z hz
    exact hp (unflat z) hz
  have ha := AnalyticOnNhd.eval_continuousLinearMap
    (ContinuousLinearMap.id ℝ (I × I → ℝ)) f
  exact congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const hn) (flat C)

end Density

section Coordinates

open MeasureTheory
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Type*} [MeasurableSpace A] {p : Measure A} {M : A → Square I}
    {k : ℕ} {R : Square I → Square J}

/-- A monoid representation that extends polynomially to singular
matrices and contains all individual matrix units in its image. -/
structure Coordinates (R : Square I → Square J) (k : ℕ) : Prop where
  identity : R 1 = 1
  compose : ∀ A B, R (A * B) = R A * R B
  entry : ∀ i j, ∃ f : Poly I, ∀ A, MvPolynomial.eval (flat A) f = R A i j
  homogeneous : ∀ (b : ℝ) (A), R (b • A) = b^k • R A
  isolate : ∀ i j, ∃ A, R A = Matrix.single i j 1

theorem coords_sum (v : J → ℝ) :
    ∑ i : J, v i • (Pi.single i 1 : J → ℝ) = v := by
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem Coordinates.functional (h : Coordinates R k) (v : J → ℝ)
    (φ : Module.Dual ℝ (J → ℝ)) :
    ∃ f : Poly I, ∀ B, MvPolynomial.eval (flat B) f = φ (R B *ᵥ v) := by
  choose z hz using h.entry
  refine ⟨∑ i, (∑ j, z i j * MvPolynomial.C (v j)) *
    MvPolynomial.C (φ (Pi.single i 1)),?_⟩
  intro B
  conv_rhs => rw [← coords_sum (R B *ᵥ v)]
  simp only [map_sum,map_mul,hz,MvPolynomial.eval_C,map_smul,smul_eq_mul]
  rfl

theorem Coordinates.at_support (h : Coordinates R k)
    (hm : AEMeasurable (flat ∘ M) p) {V : Submodule ℝ (J → ℝ)}
    (he : ∀ᵐ a ∂p, ∀ x ∈ V, R (M a) *ᵥ x ∈ V)
    {B : Square I} (hb : B ∈ essential p M) :
    ∀ x ∈ V, R B *ᵥ x ∈ V := by
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).mp
  intro φ hφ
  obtain ⟨f,hf⟩ := h.functional x φ
  have hc : IsClosed {z | MvPolynomial.eval z f = 0} :=
    isClosed_eq (MvPolynomial.continuous_eval f) continuous_const
  have h₀ : ∀ᵐ z ∂p.map (flat ∘ M), MvPolynomial.eval z f = 0 := by
    apply (ae_map_iff hm hc.measurableSet).mpr
    filter_upwards [he] with a ha
    rw [Function.comp_apply,hf]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (ha _ hx)
  rw [← hf]
  exact Measure.support_subset_of_isClosed hc h₀ hb

end Coordinates

section Irreducible

open MeasureTheory
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Type*} [MeasurableSpace A] {p : Measure A} {M : A → Square I}
    {k : ℕ} {R : Square I → Square J}

theorem Coordinates.all_invariant [Nonempty I] (h : Coordinates R k)
    (hm : AEMeasurable (flat ∘ M) p) (hd : DenseSL (essential p M))
    {V : Submodule ℝ (J → ℝ)} (he : ∀ᵐ a ∂p, ∀ x ∈ V, R (M a) *ᵥ x ∈ V)
    (B : Square I) {x : J → ℝ} (hx : x ∈ V) : R B *ᵥ x ∈ V := by
  have hw (w : List (Square I)) (ho : ∀ a ∈ w, a ∈ essential p M) : R w.prod *ᵥ x ∈ V := by
    induction w with
    | nil => simpa [h.identity] using hx
    | cons a w ih =>
      rw [List.prod_cons,h.compose,← mulVec_mulVec]
      apply h.at_support hm he (ho a (by simp))
      exact ih fun m e => ho m (List.mem_cons_of_mem _ e)
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).mp
  intro φ hφ
  obtain ⟨f,hf⟩ := h.functional x φ
  rw [← hf]
  apply on_all (k := k)
  · apply hd
    intro w ho _
    rw [hf,h.homogeneous,smul_mulVec]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (V.smul_mem _ (hw w ho))
  intro b C
  rw [hf,hf,h.homogeneous,smul_mulVec,map_smul,smul_eq_mul]

theorem Coordinates.irred [Nonempty I] (h : Coordinates R k)
    (hm : AEMeasurable (flat ∘ M) p) (hd : DenseSL (essential p M)) :
    Irred p (fun a => R (M a)) := by
  intro V he
  by_cases hh : V = ⊥
  · exact Or.inl hh
  right
  rw [Submodule.eq_bot_iff] at hh
  push Not at hh
  obtain ⟨x,hx,hx'⟩ := hh
  have hn : ∃ j, x j ≠ 0 := by
    by_contra! hz
    exact hx' (funext hz)
  obtain ⟨j,hj⟩ := hn
  have hmem (i : J) : Pi.single i (1:ℝ) ∈ V := by
    obtain ⟨B,hB⟩ := h.isolate i j
    have hy := V.smul_mem (x j)⁻¹ (h.all_invariant hm hd he B hx)
    have eq : (x j)⁻¹ • (R B *ᵥ x) = Pi.single i (1:ℝ) := by
      rw [hB,single_mulVec]
      funext r
      by_cases hr : r = i
      · subst r
        simp [hj]
      simp [hr]
    rwa [eq] at hy
  apply top_unique
  intro y _
  rw [← coords_sum y]
  exact V.sum_mem fun i _ => V.smul_mem _ (hmem i)

end Irreducible

end LocalTest.Masked.Infinity
end
