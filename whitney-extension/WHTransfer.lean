import WHWitness
import WHDiagonal

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open Real
namespace Selection

/-- One witness inequality suffices at each order. -/
lemma transfer (w v : Weight) {k : ℕ} (hk : 0 < k) {d : ℝ} (hd : 0 < d)
    (h : w.K (v.test k / d / 2) ≤ v.K (v.test k) + 1) :
    (1/d)^k * v.L k ≤ exp 1 * (2 * exp 2)^k * w.L k := by
  have hv := v.test_pos hk
  have hp := v.L_pos k
  have hq := w.L_pos k
  have h1 := v.dual_witness hk
  have h2 := w.dual_test (show 0 < v.test k / d / 2 by positivity) hk
  rw [log_div (by positivity) (by norm_num), log_div hv.ne' hd.ne'] at h2
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) hp.ne', log_pow, log_div one_ne_zero hd.ne',
    log_one, log_mul (by positivity) hq.ne', log_mul (exp_pos _).ne' (by positivity),
    log_exp, log_pow, log_mul (by norm_num) (exp_pos _).ne', log_exp]
  linarith only [h,h1,h2]

lemma full_bound {p q : ℕ → ℝ} {b c : ℝ}
    (hq : ∀ j, 0 < q j) (hb : 0 < b) (hc : 0 < c)
    (he : ∀ᶠ j : ℕ in atTop, p j ≤ c * b^j * q j) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, p j ≤ C * b^j * q j := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  let f := fun j => |p j| / (b^j*q j)
  let S := ∑ j ∈ range m, f j
  have hf (j) : 0 ≤ f j := div_nonneg (abs_nonneg _) (mul_pos (pow_pos hb j) (hq j)).le
  have hS : 0 ≤ S := sum_nonneg fun j _ => hf j
  refine ⟨c+S,by positivity,?_⟩
  intro j
  have hqj := hq j
  rcases le_or_gt m j with h|h
  · exact (hm j h).trans (by gcongr; exact le_add_of_nonneg_right hS)
  have hle : f j ≤ S := single_le_sum (f := f) (fun i _ => hf i) (mem_range.mpr h)
  rw [mul_assoc]
  exact (le_abs_self _).trans ((div_le_iff₀ (by positivity : 0 < b^j*q j)).mp
    (hle.trans (le_add_of_nonneg_left hc.le)))

end Selection

end MixedWhitney
