import TSBootstrap

noncomputable section
namespace ThinSums

variable {a r M d γ : ℝ}

lemma absorption_scale (hm : 0 < M) (he : 1 < d * γ) :
    ∃ δ > 0, ∀ x : ℝ, 0 < x → x < δ → M * (2 * x ^ d) ^ γ < x := by
  have hp : 0 < d * γ - 1 := by linarith
  have hC : 0 < M * 2 ^ γ := by positivity
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp
    ((Real.continuous_rpow_const hp.le).continuousAt (x := 0)) (1 / (M * 2 ^ γ))
      (by positivity)
  refine ⟨δ, hδ, fun x hx hsmall => ?_⟩
  have ht := h (x := x) (by simpa [Real.dist_eq, abs_of_pos hx] using hsmall)
  rw [Real.dist_eq, Real.zero_rpow hp.ne', sub_zero,
      abs_of_pos (Real.rpow_pos_of_pos hx _)] at ht
  have hh := mul_lt_mul_of_pos_right ((lt_div_iff₀ hC).mp ht) hx
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg hx.le d),
      ← Real.rpow_mul hx.le]
  have hx' : x ^ (d * γ) = x ^ (d * γ - 1) * x := by
    have h1 := Real.rpow_add hx (d * γ - 1) 1
    simpa using h1
  rw [hx']
  linarith

/-- Absorb the Taylor error using the strict exponent gain. There is no
    smallness assumption on the coefficient M. -/
theorem absorb_error (hm : 0 < M) (hd : 0 < d) (hg : 0 < γ)
    (he : 1 < d * γ) :
    ∃ δ > 0, ∀ a r : ℝ, 0 ≤ a → a < δ → 0 ≤ r →
      a ≤ M * (r + a ^ d) ^ γ →
      a ^ d ≤ r ∧ a ≤ M * 2 ^ γ * r ^ γ ∧
      a ^ d ≤ (M * 2 ^ γ) ^ d * r ^ (γ * d) := by
  obtain ⟨δ, hδ, h⟩ := absorption_scale hm he
  refine ⟨δ, hδ, fun a r ha hsmall hr h0 => ?_⟩
  have had := Real.rpow_nonneg ha d
  have h1 : a ^ d ≤ r := by
    by_contra! hbad
    rcases ha.eq_or_lt with hzero | hpos
    · subst a
      rw [Real.zero_rpow hd.ne'] at hbad
      exact (not_lt.mpr hr) hbad
    · have hcmp : r + a ^ d ≤ 2 * a ^ d := by linarith
      have hu := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (add_nonneg hr had) hcmp hg.le) hm.le
      exact (not_lt.mpr (h0.trans hu)) (h a hpos hsmall)
  have h2 : a ≤ M * 2 ^ γ * r ^ γ := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr]
    exact h0.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (add_nonneg hr had) (by linarith) hg.le) hm.le)
  refine ⟨h1, h2, ?_⟩
  rw [Real.rpow_mul hr, ← Real.mul_rpow (by positivity) (Real.rpow_nonneg hr γ)]
  exact Real.rpow_le_rpow ha h2 hd.le

end ThinSums
