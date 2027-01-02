import WHAssociated

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open Real

@[simp] theorem Weight.L_zero (w : Weight) : w.L 0 = 1 := by
  refine le_antisymm (by simpa using w.L_le_M 0) ?_
  apply le_least
  intro i hi
  simp [Nat.eq_zero_of_le_zero hi]

namespace BMT

theorem comparison {g : Gauge} {w : Weight} {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d)
    (h : ∀ t, 0 < t → w.K (t/a) ≤ d*(1+g.F t)) (k : ℕ) :
    g.seq d k ≤ exp d * a^k * w.L k := by
  rcases k.eq_zero_or_pos with hk|hk
  · simpa [hk,g.seq_zero hd] using one_le_exp_iff.mpr hd.le
  have hp := w.L_pos k
  rw [← log_le_log_iff (g.seq_pos _ _) (by positivity), g.seq_eq hd, log_exp,
    log_mul (by positivity) hp.ne', log_mul (by positivity) (by positivity),
    log_exp, log_pow]
  apply Majorant.coeff_le
  intro t ht
  have hu := w.dual_test (div_pos ht ha) hk
  rw [log_div ht.ne' ha.ne'] at hu
  change k * log t - d*g.F t ≤ _
  linarith only [hu,h t ht]

/-- Profile bounded at every reciprocal parameter. -/
def Beurling (g : Gauge) (p : ℕ → ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, p k ≤ B * g.seq d k

namespace Condition
variable {ω σ : Gauge} {C b : ℝ}

theorem any_scale (h : Condition ω.F σ.F C) (hb : 0 < b) {a : ℝ} (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ∀ k, σ.seq d k ≤ exp d * a^k * (h.target hb).L k := by
  obtain ⟨D,hD,hD'⟩ := σ.dilate (show 0 < 2/a by positivity)
  have hc := h.pos
  refine ⟨b*(2*C)*(1+D),by positivity,comparison ha (by positivity) ?_⟩
  intro t ht
  have hd := hD' t ht
  rw [div_mul_eq_mul_div] at hd
  refine (h.target_cost hb (div_pos ht ha)).trans ?_
  rw [← mul_div_assoc, mul_assoc (b*(2*C))]
  exact mul_le_mul_of_nonneg_left (by linarith only [hd,σ.nonneg t ht]) (by positivity)

theorem strict_bound (h : Condition ω.F σ.F C) (hb : 0 < b)
    {p : ℕ → ℝ} (hp : Beurling σ p) :
    Smaller p (h.target hb).L := by
  intro a ha
  obtain ⟨d,hd,hd'⟩ := h.any_scale hb (half_pos ha)
  obtain ⟨B,hB,hB'⟩ := hp d hd
  apply Selection.geometric_absorb (half_pos ha) (half_lt_self ha)
    (C := B*exp d) (fun j => ((h.target hb).L_pos j).le)
  intro j
  apply (hB' j).trans
  rw [mul_assoc B, mul_assoc B]
  exact mul_le_mul_of_nonneg_left (hd' j) hB.le

/-- For a fixed source step, the choice b=d/(2C) works with one
    additional factor 2^k. The target is proved nonquasianalytic. -/
theorem roumieu (h : Condition ω.F σ.F C) {d : ℝ} (hd : 0 < d) :
    ∃ W : Weight, (∀ k, W.M k = ω.seq (d/(2*C)) k) ∧
      ∀ k : ℕ, σ.seq d k ≤ exp d * 2^k * W.L k := by
  have hc := h.pos
  have hb : 0 < d/(2*C) := by positivity
  refine ⟨h.target hb,h.target_M hb,comparison (by norm_num) hd ?_⟩
  intro t ht
  simpa [show 2*(t/2)=t by ring, div_mul_cancel₀ d (show (2:ℝ)*C ≠ 0 by positivity)]
    using h.target_cost hb (half_pos ht)

end Condition
end BMT

end MixedWhitney
