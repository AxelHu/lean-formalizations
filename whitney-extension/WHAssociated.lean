import WHGauge

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open Real
namespace BMT

lemma associated_scale {g f : Gauge} {a b d B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h : ∀ x, 0 < x → d*f.F (a*x) ≤ B + b*g.F x) (j : ℕ) :
    a^j * g.seq b j ≤ exp B * f.seq d j := by
  have hj := g.seq_pos b j
  have hk := f.seq_pos d j
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) hj.ne', log_pow,
    log_mul (exp_pos _).ne' hk.ne', log_exp,
    g.seq_eq hb, f.seq_eq hd, log_exp, log_exp, ← le_sub_iff_add_le']
  apply Majorant.coeff_le
  intro x hx
  have ht := (f.power d hd).le_coeff (mul_pos ha hx) j
  change j * log (a*x) - d * f.F (a*x) ≤ _ at ht
  rw [log_mul ha.ne' hx.ne'] at ht
  change j * log x - b*g.F x ≤ _
  linarith only [ht,h x hx]

/-- Absorb every geometric factor into a single change of step. -/
theorem Gauge.absorb (g : Gauge) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ d, 0 < d ∧ ∀ j : ℕ, a^j * g.seq b j ≤ exp b * g.seq d j := by
  obtain ⟨D,hD,h⟩ := g.dilate ha
  refine ⟨b/D,by positivity,associated_scale ha hb (div_pos hb hD) ?_⟩
  intro x hx
  apply (mul_le_mul_of_nonneg_left (h x hx) (div_pos hb hD).le).trans
  rw [← mul_assoc, div_mul_cancel₀ _ hD.ne', mul_add, mul_one]

lemma weighted_avg {g : Gauge} {b : ℝ} (hb : 0 < b) (t : ℝ) (n : ℕ) :
    avg (g.power b hb).F t n = b * avg g.F t n := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

namespace Condition
variable {ω σ : Gauge} {C b : ℝ}

theorem power_bound (h : Condition ω.F σ.F C) (hb : 0 < b)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    avg (ω.power b hb).F t n ≤ b*(2*C)*(1+σ.F t) := by
  rw [weighted_avg, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.avg_bound ω.nonneg ω.mono ht n) hb.le

def target (h : Condition ω.F σ.F C) (hb : 0 < b) : Weight :=
  (ω.power b hb).toWeight (h.power_bound hb (by norm_num : (0:ℝ) < 2))

lemma target_M (h : Condition ω.F σ.F C) (hb : 0 < b) (j : ℕ) :
    (h.target hb).M j = ω.seq b j := by
  have hp := (h.target hb).M_pos j
  rw [← exp_log hp, ω.seq_eq hb]
  exact congrArg exp ((ω.power b hb).log_prod_quot j)

lemma target_cost (h : Condition ω.F σ.F C) (hb : 0 < b)
    {x : ℝ} (hx : 0 < x) :
    (h.target hb).K x ≤ b*(2*C)*(1+σ.F (2*x)) := by
  have ht := (ω.power b hb).toWeight_cost
    (h.power_bound hb (by norm_num : (0:ℝ) < 2))
    (show 0 < 2*x by positivity) (h.power_bound hb (by positivity))
  rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht

end Condition
end BMT

end MixedWhitney
