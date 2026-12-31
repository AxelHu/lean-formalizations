import Mesh.Boxes
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-! # Real singular axes without measurable diagonalization -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Mesh
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut

section NormalAxes

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

open Module LinearMap
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : E →L[ℝ] E} {L : E →L[ℝ] Block d} {o : Block d}
local notation "dim" => finrank ℝ E

/-- A basis is used for a single operator at a time. -/
def right (A : E →L[ℝ] E) :=
  A.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis (n := dim) rfl

def axisLength (A : E →L[ℝ] E) (i : Fin dim) := A.toLinearMap.singularValues i.val

lemma length_nn (A : E →L[ℝ] E) (i : Fin dim) : 0 ≤ axisLength A i :=
  A.toLinearMap.singularValues_nonneg i.val

theorem length_axis (A : E →L[ℝ] E) (i : Fin dim) :
    ‖A (right A i)‖ = axisLength A i := by
  have h := A.toLinearMap.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i
  have he : (adjoint A.toLinearMap) (A.toLinearMap (right A i)) = (axisLength A i)^2 • right A i := by
    rw [axisLength,sq_singularValues_fin A.toLinearMap rfl i]
    exact h
  have hs : ‖A (right A i)‖^2 = (axisLength A i)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪A.toLinearMap (right A i),A.toLinearMap (right A i)⟫ = _
    rw [← adjoint_inner_right,he,real_inner_smul_right,real_inner_self_eq_norm_sq,
      (right A).orthonormal.1 i]
    ring
  nlinarith [length_nn A i,norm_nonneg (A (right A i))]

lemma coord_le (A : E →L[ℝ] E) (x : E) (i : Fin dim) :
    |(right A).repr x i| ≤ ‖x‖ := by
  rw [OrthonormalBasis.repr_apply_apply]
  simpa only [(right A).orthonormal.1 i,one_mul] using abs_real_inner_le_norm (right A i) x

end NormalAxes

section ProjectionAxes

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

open Module LinearMap
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : E →L[ℝ] E} {L : E →L[ℝ] Block d} {o : Block d}
local notation "dim" => finrank ℝ E

def normalized (L : E →L[ℝ] Block d) (A : E →L[ℝ] E) (r : Block dim) (i : Fin dim) :=
  (r i)⁻¹ • L (A (right A i))

def coefficients (A : E →L[ℝ] E) (r : Block dim) (x : E) : Block dim :=
  fun i ↦ (right A).repr x i * r i

variable {r : Block (Module.finrank ℝ E)}
theorem recover (hr : ∀ i, 0 < r i) (o : Block d)
    (L : E →L[ℝ] Block d) (A : E →L[ℝ] E) (x : E) :
    patch o (normalized L A r) (coefficients A r x) = o + L (A x) := by
  unfold patch
  congr 1
  calc
    _ = L (A (∑ i, (right A).repr x i • right A i)) := by
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [normalized,coefficients,smul_smul,mul_assoc,mul_inv_cancel₀ (hr i).ne',
        mul_one,map_smul,map_smul]
    _ = _ := by rw [OrthonormalBasis.sum_repr]

lemma normalized_bound (hr : ∀ i, 0 < r i) (h : ∀ i, ‖L‖ * axisLength A i ≤ r i)
    (i : Fin dim) : ‖normalized L A r i‖ ≤ 1 := by
  rw [normalized,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (hr i),
    inv_mul_le_iff₀ (hr i),mul_one]
  exact (L.le_opNorm _).trans (by rw [length_axis]; exact h i)

def allowance (δ : ℝ) (n : ℕ) := exp (δ*n)

lemma allowance_pos (δ : ℝ) (n : ℕ) : 0 < allowance δ n := exp_pos _

lemma lower_length (c : Block m) (δ : ℝ) (n : ℕ) (i : Fin m) : 0 < width c δ n i := exp_pos _

lemma allowance_mul (c : Block m) (δ ε : ℝ) (n : ℕ) (i : Fin m) :
    allowance δ n * width c ε n i = width c (δ+ε) n i := by
  rw [allowance,width,width,← exp_add]
  congr 1
  ring

end ProjectionAxes

section Buffer

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

open Module LinearMap
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : E →L[ℝ] E} {L : E →L[ℝ] Block d} {o : Block d}
local notation "dim" => finrank ℝ E

def tubeRadius (t δ : ℝ) (n : ℕ) := depth t n / (allowance δ n * allowance δ n)

lemma tube_pos (t δ : ℝ) (n : ℕ) : 0 < tubeRadius t δ n :=
  div_pos (depth_pos t n) (mul_pos (allowance_pos _ _) (allowance_pos _ _))

/-- An open certificate for the existence of an enclosing ellipsoid.
The singular axes themselves are never chosen as a function of a word. -/
def permitted (c : Block dim) (t δ : ℝ) (n : ℕ) :=
  ⋃ A : E →L[ℝ] E, ⋃ (_ : ∀ i, axisLength A i ≤ width c δ n i),
    ball A (tubeRadius t δ n)

lemma permitted_open (c : Block dim) (t δ : ℝ) (n : ℕ) :
    IsOpen (permitted (E := E) c t δ n) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball

lemma allowed {c : Block dim} (h : ∀ i, axisLength A i ≤ width c η n i) (t : ℝ) :
    A ∈ permitted c t η n :=
  mem_iUnion₂.mpr ⟨A,h,mem_ball_self (tube_pos ..)⟩

omit [FiniteDimensional ℝ E] in
lemma project_near (o : Block d) {x : E}
    (hL : ‖L‖ ≤ allowance η n) (hx : ‖x‖ ≤ allowance η n)
    (h : dist B A < tubeRadius t η n) :
    dist (o + L (B x)) (o + L (A x)) ≤ depth t n := by
  rw [dist_add_left,dist_eq_norm,← map_sub,← ContinuousLinearMap.sub_apply]
  rw [dist_eq_norm,tubeRadius,lt_div_iff₀
    (mul_pos (allowance_pos _ _) (allowance_pos _ _))] at h
  calc
    _ ≤ ‖L‖ * (‖B-A‖ * ‖x‖) := (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((B-A).le_opNorm x) (norm_nonneg _))
    _ ≤ allowance η n * (‖B-A‖ * allowance η n) :=
      mul_le_mul hL (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) (by positivity) (allowance_pos _ _).le
    _ = ‖B-A‖ * (allowance η n * allowance η n) := by ring
    _ ≤ _ := h.le

end Buffer

section ProjectBox

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

open Module LinearMap
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : E →L[ℝ] E} {L : E →L[ℝ] Block d} {o : Block d}
local notation "dim" => finrank ℝ E

theorem enclosed {c : Block dim} {δ : ℝ} (o : Block d) (hL : ‖L‖ ≤ allowance δ n)
    (hB : B ∈ permitted c t δ n) :
    Box c t (3*δ) n ((fun x ↦ o + L (B x)) '' {x | ‖x‖ ≤ allowance δ n}) := by
  obtain ⟨A,hA,hd⟩ := mem_iUnion₂.mp hB
  let r := width c (δ+δ) n
  have hr : ∀ i, 0 < r i := fun i ↦ lower_length c _ _ i
  have ha : ∀ i, ‖L‖ * axisLength A i ≤ r i := by
    intro i
    refine (mul_le_mul hL (hA i) (length_nn ..) (allowance_pos _ _).le).trans_eq ?_
    exact allowance_mul c δ δ n i
  refine ⟨o,normalized L A r,normalized_bound hr ha,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨coefficients A r x,?_,?_⟩
  · intro i
    rw [coefficients,abs_mul,abs_of_pos (hr i)]
    apply le_trans (mul_le_mul_of_nonneg_right ((coord_le A x i).trans hx) (hr i).le)
    unfold r
    rw [allowance_mul,show δ+(δ+δ) = 3*δ by ring]
  rw [recover hr]
  exact project_near o hL hx hd

end ProjectBox

end Mesh
end
