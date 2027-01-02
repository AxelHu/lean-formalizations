import FWEigen

noncomputable section
open Matrix Finset
namespace FiniteWhitney
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq τ] {δ : ℝ}

theorem det_ratio_trace_bound {A : Matrix τ τ ℝ} (hA : A.PosSemidef)
    (hcap : (1 - A).PosSemidef) :
    1 - (1 + A).det / 2 ^ Fintype.card τ ≤ (1 - A).trace / 2 ∧
    (1 - A).trace / 2 ≤ Fintype.card τ * (1 - (1 + A).det / 2 ^ Fintype.card τ) := by
  let h := (PosSemidef.one.add hA).isHermitian
  let f : τ → ℝ := fun i => h.eigenvalues i / 2
  have h₀ : ∀ i, 0 ≤ f i := fun i => div_nonneg
    ((PosSemidef.one.add hA).eigenvalues_nonneg i) (by norm_num)
  have h₁ : ∀ i, f i ≤ 1 := fun i => (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (by simpa using eval_cap hA hcap i)
  have hs : ∑ i, (1 - f i) = (1 - A).trace / 2 := by
    have ht : ∑ i, h.eigenvalues i = (1 + A).trace := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using h.trace_eq_sum_eigenvalues.symm
    unfold f
    rw [sum_sub_distrib, ← sum_div, ht, trace_add, trace_sub, trace_one]
    simp
    ring
  have hp : ∏ i, f i = (1 + A).det / 2 ^ Fintype.card τ := by
    have ht : ∏ i, h.eigenvalues i = (1 + A).det := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using h.det_eq_prod_eigenvalues.symm
    unfold f
    rw [prod_div_distrib, ht, prod_const, card_univ]
  rw [← hs, ← hp]
  exact ⟨prod_loss f h₀ h₁ univ, sum_loss f h₀ h₁⟩

/-- A single condition on the two distance matrices H, L. -/
def doubles (H L : Matrix ι ι ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  2^d * (1 - ε) * H.det ≤ (H + L).det

theorem doubles_iff (X : Matrix ι κ ℝ) (U : Matrix κ τ ℝ)
    (hδ : 0 < δ) (ε : ℝ) :
    doubles (gram X δ) (X * U * (X * U)ᵀ) (Fintype.card τ) ε ↔
      1 - (1 + recovery X δ U).det / 2 ^ Fintype.card τ ≤ ε := by
  have h := gram_pos hδ X
  have hd := h.det_pos
  unfold doubles recovery
  rw [det_add_mul _ _ ((isUnit_iff_isUnit_det _).mp h.isUnit), mul_comm _ (gram X δ).det,
    mul_le_mul_iff_right₀ hd, sub_le_comm, le_div_iff₀ (by positivity : (0:ℝ) < 2 ^ Fintype.card τ)]
  rw [mul_comm (2 ^ Fintype.card τ : ℝ)]

/-- The doubled determinant controls the requested block of coefficients. -/
theorem sample_bound (X : Matrix ι κ ℝ) (U : Matrix κ τ ℝ) (hU : Uᵀ * U = 1)
    (hδ : 0 < δ) {ε : ℝ}
    (h : doubles (gram X δ) (X * U * (X * U)ᵀ) (Fintype.card τ) ε)
    (c : κ → ℝ) :
    ∑ i, (U.col i ⬝ᵥ c)^2 ≤ 2 * Fintype.card τ * ε * cost X δ c c := by
  have hv := (doubles_iff X U hδ ε).mp h
  have hs := (det_ratio_trace_bound (recovery_psd X U hδ) (recovery_cap X U hδ hU)).2
  apply defect_controls X U hδ
  rw [defect_trace, hU]
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) (Fintype.card τ))]

/-- Conversely simultaneous quadratic estimates force the determinant test. -/
theorem determinant_of_bounds (X : Matrix ι κ ℝ) (U : Matrix κ τ ℝ)
    (hU : Uᵀ * U = 1) (hδ : 0 < δ) {s ε : ℝ} (hs : 0 ≤ s)
    (he : Fintype.card τ * s ≤ 2 * ε)
    (hb : ∀ i, ∀ c : κ → ℝ, (U.col i ⬝ᵥ c)^2 ≤ s * cost X δ c c) :
    doubles (gram X δ) (X * U * (X * U)ᵀ) (Fintype.card τ) ε := by
  rw [doubles_iff X U hδ]
  have hd := recovery_controls_defect X U hδ hs hb
  rw [defect_trace, hU] at hd
  have h₀ := (det_ratio_trace_bound (recovery_psd X U hδ) (recovery_cap X U hδ hU)).1
  linarith

end FiniteWhitney
