import FWResidual

noncomputable section
open Matrix Finset
namespace FiniteWhitney

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G A : Matrix ι ι ℝ}

def reward (G : Matrix ι ι ℝ) (y z : ι → ℝ) : ℝ :=
  2 * (z ⬝ᵥ y) - z ⬝ᵥ (G *ᵥ z)

lemma gram_solve (h : G.PosDef) (y : ι → ℝ) :
    G *ᵥ G⁻¹ *ᵥ y = y := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det G).mp h.isUnit), one_mulVec]

/-- The optimizer and the exact loss away from it. -/
theorem reward_residual (h : G.PosDef) (y z : ι → ℝ) :
    y ⬝ᵥ (G⁻¹ *ᵥ y) - reward G y z =
      (z - G⁻¹ *ᵥ y) ⬝ᵥ (G *ᵥ (z - G⁻¹ *ᵥ y)) := by
  let v := G⁻¹ *ᵥ y
  have hs := h.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at hs
  have he : v ⬝ᵥ (G *ᵥ z) = z ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, gram_solve h, dotProduct_comm]
  rw [reward, mulVec_sub, gram_solve h, sub_dotProduct, dotProduct_sub, dotProduct_sub, he,
    dotProduct_comm (G⁻¹ *ᵥ y) y]
  ring

theorem inverse_variational (h : G.PosDef) (y : ι → ℝ) :
    IsGreatest (Set.range (reward G y)) (y ⬝ᵥ (G⁻¹ *ᵥ y)) := by
  constructor
  · refine ⟨G⁻¹ *ᵥ y, ?_⟩
    apply Eq.symm
    rw [← sub_eq_zero, reward_residual h, sub_self, zero_dotProduct]
  · rintro _ ⟨z,rfl⟩
    rw [← sub_nonneg, reward_residual h]
    simpa only [star_trivial] using
      h.posSemidef.dotProduct_mulVec_nonneg (z - G⁻¹ *ᵥ y)

theorem inverse_energy_antitone (ha : A.PosDef) (hg : G.PosDef)
    (h : ∀ z, z ⬝ᵥ (A *ᵥ z) ≤ z ⬝ᵥ (G *ᵥ z)) (y : ι → ℝ) :
    y ⬝ᵥ (G⁻¹ *ᵥ y) ≤ y ⬝ᵥ (A⁻¹ *ᵥ y) := by
  obtain ⟨z,hz⟩ := (inverse_variational hg y).1
  rw [← hz]
  exact (sub_le_sub_left (h z) (2 * (z ⬝ᵥ y))).trans
    ((inverse_variational ha y).2 ⟨z,rfl⟩)

end FiniteWhitney
