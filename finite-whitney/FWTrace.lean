import FWResidual

noncomputable section
open Matrix Finset
namespace FiniteWhitney
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι]
  {δ : ℝ} (X : Matrix ι κ ℝ) (U : Matrix κ τ ℝ)

/-- The recovery matrix on the target coordinates. -/
def recovery (X : Matrix ι κ ℝ) (δ : ℝ) (U : Matrix κ τ ℝ) : Matrix τ τ ℝ :=
  (X * U)ᵀ * (gram X δ)⁻¹ * (X * U)

/-- Total defect, computable in sample space. -/
def defect (X : Matrix ι κ ℝ) (δ : ℝ) (U : Matrix κ τ ℝ) : ℝ :=
  (Uᵀ * U).trace - ((gram X δ)⁻¹ * (X * U * (X * U)ᵀ)).trace

theorem defect_trace :
    defect X δ U = (Uᵀ * U - recovery X δ U).trace := by
  unfold defect recovery
  rw [trace_sub, ← Matrix.mul_assoc (gram X δ)⁻¹, trace_mul_cycle,
    Matrix.mul_assoc (X * U)ᵀ]

theorem gap_form (u : κ → ℝ) :
    gap X δ u = u ⬝ᵥ u - (X *ᵥ u) ⬝ᵥ ((gram X δ)⁻¹ *ᵥ X *ᵥ u) := by
  rw [gap, residual, dotProduct_sub, dotProduct_comm u (Xᵀ *ᵥ _),
    mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm _ (X *ᵥ u)]

theorem gap_pullback (u : τ → ℝ) :
    gap X δ (U *ᵥ u) = u ⬝ᵥ ((Uᵀ * U - recovery X δ U) *ᵥ u) := by
  rw [gap_form, Matrix.sub_mulVec, dotProduct_sub, recovery]
  simp only [← mulVec_mulVec, dotProduct_mulVec u Uᵀ, dotProduct_mulVec u (X * U)ᵀ,
    vecMul_transpose, ← mulVec_mulVec]

theorem defect_sum : defect X δ U = ∑ i, gap X δ (U.col i) := by
  classical
  rw [defect_trace, trace]
  exact sum_congr rfl fun i _ => by
    rw [← mulVec_single_one U, gap_pullback, single_dotProduct, one_mul, mulVec_single_one]
    rfl

theorem defect_nonneg (hδ : 0 < δ) : 0 ≤ defect X δ U := by
  rw [defect_sum]
  exact sum_nonneg fun _ _ => gap_nonneg hδ X _

theorem defect_controls (hδ : 0 < δ) {s : ℝ} (hd : defect X δ U ≤ s)
    (c : κ → ℝ) :
    ∑ i, (U.col i ⬝ᵥ c)^2 ≤ s * cost X δ c c := by
  calc
    _ ≤ ∑ i, gap X δ (U.col i) * cost X δ c c :=
      sum_le_sum fun _ _ => gap_controls hδ X _ _
    _ ≤ _ := by
      rw [← sum_mul, ← defect_sum]
      exact mul_le_mul_of_nonneg_right hd (cost_nonneg hδ X c)

theorem recovery_controls_defect (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s)
    (hb : ∀ i, ∀ c : κ → ℝ, (U.col i ⬝ᵥ c)^2 ≤ s * cost X δ c c) :
    defect X δ U ≤ Fintype.card τ * s := by
  rw [defect_sum]
  calc
    _ ≤ ∑ _i : τ, s := sum_le_sum fun i _ => (gap_le_iff hδ X _ hs).mpr (hb i)
    _ = _ := by simp

end FiniteWhitney
