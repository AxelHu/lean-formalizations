import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! Squared Gram volumes and contraction. The first three lemmas use
the Gram calculation from TwoStrips/Gram.lean (math-research at
00f485bc, copyright 2026 AxelHu, MIT). -/

open Matrix InnerProductSpace
open scoped Matrix RealInnerProductSpace

noncomputable section
namespace MahlerCurves
variable {r : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem orthogonal_pivot (v : Fin r → E) (i : Fin r) :
    ⟪gramSchmidt ℝ v i, v i⟫ = ‖gramSchmidt ℝ v i‖^2 := by
  conv_lhs => rhs; rw [gramSchmidt_def'' ℝ v i]
  rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum]
  suffices (∑ j ∈ Finset.Iio i,
      ⟪gramSchmidt ℝ v i, (⟪gramSchmidt ℝ v j, v i⟫ / ‖gramSchmidt ℝ v j‖^2) •
        gramSchmidt ℝ v j⟫) = 0 by simpa using this
  apply Finset.sum_eq_zero
  intro j hj
  have hji : j < i := Finset.mem_Iio.mp hj
  rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ v hji.ne', mul_zero]

theorem pivot_error_span (v : Fin r → E) (i : Fin r) :
    gramSchmidt ℝ v i - v i ∈ Submodule.span ℝ (v '' Set.Iio i) := by
  rw [← span_gramSchmidt_Iio ℝ v i]
  rw [gramSchmidt_def'' ℝ v i, sub_add_cancel_left]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)

/-- Determinant of the Gram matrix as a product of squared residuals. -/
theorem gram_det (v : Fin r → E) :
    (Matrix.of fun i j => ⟪v i, v j⟫).det =
      ∏ i, ‖gramSchmidt ℝ v i‖^2 := by
  let g := gramSchmidt ℝ v
  let c : Fin r → Fin r → ℝ := fun i j => ⟪g j, v i⟫ / ‖g j‖^2
  let L : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j =>
    (if j = i then 1 else 0) + (if j ∈ Finset.Iio i then c i j else 0)
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => ⟪g j, v i⟫
  have hl : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    simp [L, hij.ne', hij.not_gt]
  have ha : A.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    exact gramSchmidt_inv_triangular ℝ v hij
  have hprod : Matrix.of (fun i j => ⟪v i, v j⟫) = A * Lᵀ := by
    ext i j
    rw [Matrix.of_apply, mul_apply]
    conv_lhs => rhs; rw [gramSchmidt_def'' ℝ v j]
    simp only [inner_add_right, inner_sum, real_inner_smul_right, transpose_apply, L,
      Matrix.of_apply, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter,
      Finset.filter_univ_mem]
    congr 1
    · exact real_inner_comm _ _
    · apply Finset.sum_congr rfl
      intro l _
      change c j l * ⟪v i, g l⟫ = ⟪g l, v i⟫ * c j l
      rw [real_inner_comm, mul_comm]
  have hld : L.det = 1 := by
    rw [det_of_lowerTriangular L hl]
    simp [L]
  rw [hprod, det_mul, det_transpose, hld, mul_one, det_of_lowerTriangular A ha]
  exact Finset.prod_congr rfl fun i _ => orthogonal_pivot v i


variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open scoped Classical in
def sqVol (v : ι → E) : ℝ := (Matrix.gram ℝ v).det

theorem sqVol_eq [DecidableEq ι] (v : ι → E) :
    sqVol v = (Matrix.gram ℝ v).det := by
  unfold sqVol
  congr 1

theorem sqVol_nonneg (v : ι → E) : 0 ≤ sqVol v := by
  classical
  exact (Matrix.posSemidef_gram ℝ v).det_nonneg

theorem sqVol_pos {v : ι → E} (h : LinearIndependent ℝ v) : 0 < sqVol v := by
  classical
  exact (Matrix.posDef_gram_of_linearIndependent h).det_pos

theorem sqVol_reindex (v : ι → E) (e : κ ≃ ι) :
    sqVol (v ∘ e) = sqVol v := by
  classical
  exact Matrix.det_submatrix_equiv_self e (Matrix.gram ℝ v)

theorem sqVol_fin (v : Fin r → E) :
    sqVol v = ∏ i, ‖gramSchmidt ℝ v i‖^2 := by
  rw [sqVol_eq]
  exact gram_det v

theorem pivot_min (v : Fin r → E) (i : Fin r) (y : E)
    (hy : y - v i ∈ Submodule.span ℝ (v '' Set.Iio i)) :
    ‖gramSchmidt ℝ v i‖^2 ≤ ‖y‖^2 := by
  let z := gramSchmidt ℝ v i
  have hm : y - z ∈ Submodule.span ℝ (v '' Set.Iio i) := by
    simpa [z] using Submodule.sub_mem _ hy (pivot_error_span v i)
  have ho : ⟪z, y - z⟫ = 0 := by
    suffices ∀ w ∈ Submodule.span ℝ (v '' Set.Iio i), ⟪z,w⟫ = 0 from this _ hm
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w h =>
      obtain ⟨j,hj,rfl⟩ := h
      exact gramSchmidt_inv_triangular ℝ v hj
    | zero => exact inner_zero_right _
    | add u w _ _ hu hw => rw [inner_add_right,hu,hw,add_zero]
    | smul a x _ hx => rw [real_inner_smul_right, hx, mul_zero]
  have h := sq_nonneg ‖y - z‖
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,ho,
    real_inner_self_eq_norm_sq,real_inner_comm z y] at h
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at ho
  change ‖z‖^2 ≤ _
  linarith

theorem sqVol_contract (v : ι → E) (f : E →ₗ[ℝ] F)
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    sqVol (f ∘ v) ≤ sqVol v := by
  let e := (Fintype.equivFin ι).symm
  rw [← sqVol_reindex (f ∘ v) e, ← sqVol_reindex v e, sqVol_fin, sqVol_fin]
  apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
  intro i _
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) (hf _) 2)
  apply pivot_min
  have h := Submodule.mem_map_of_mem (f := f) (pivot_error_span (v ∘ e) i)
  rw [map_sub,Submodule.map_span,Set.image_image] at h
  exact h

end MahlerCurves
