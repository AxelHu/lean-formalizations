import WHCharges
import WHCap

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open Real
namespace Weight
variable (w : Weight)

/-- To the left of the next quotient the entire remaining charge is linear. -/
lemma K_tail {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : t ≤ w.u m) :
    w.K t = (∑ i ∈ range m, beta (t/w.u i)) + t*w.R m := by
  unfold K R
  rw [← (w.beta_summable ht).sum_add_tsum_nat_add m, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  rw [beta_small ((div_le_one (w.positive _)).mpr
    (hm.trans (w.mono (Nat.le_add_left _ _))))]
  ring

lemma K_clip {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 0 < k)
    (h : w.u (k-1) ≤ t) :
    k * log t - w.K t ≤ k * log (w.u (k-1)) - w.K (w.u (k-1)) := by
  let a := w.u (k-1)
  have ha : 0 < a := w.positive _
  have hs (x : ℝ) (hx : a ≤ x) :
      (∑ i ∈ range k, beta (x / w.u i)) =
        k + (k * log x - log (w.M k)) := by
    have hx' := ha.trans_le hx
    unfold M
    rw [← log_monomial w.positive hx']
    have e (i) (hi : i ∈ range k) : beta (x/w.u i) = 1+log (x/w.u i) := by
      have hil := mem_range.mp hi
      exact beta_large ((one_le_div (w.positive _)).mpr
        ((w.mono (show i ≤ k-1 by omega)).trans hx))
    rw [sum_congr rfl e, sum_add_distrib]
    simp
  have he (x : ℝ) (hx : a ≤ x) :
      w.K x = k + (k * log x - log (w.M k)) +
        ∑' i, beta (x / w.u (i+k)) := by
    unfold K
    rw [← (w.beta_summable (ha.trans_le hx)).sum_add_tsum_nat_add k, hs x hx]
  have hsum (x : ℝ) (hx : 0 < x) : Summable fun i => beta (x/w.u (i+k)) :=
    (summable_nat_add_iff k).mpr (w.beta_summable hx)
  have hlim := (hsum a ha).tsum_le_tsum
    (fun i => beta_mono (div_pos ha (w.positive _))
      (div_le_div_of_nonneg_right h (w.positive _).le)) (hsum t ht)
  change k * log t - w.K t ≤ k * log a - w.K a
  rw [he t h, he a le_rfl]
  linarith only [hlim]

lemma lower_by_index {t : ℝ} (ht : 0 < t) {k i : ℕ} (hi : i ≤ k)
    (h : t ≤ w.u (k-1)) :
    i * log t - log (w.M i) + t*w.R (k-1) ≤ w.K t := by
  rw [w.K_tail ht h, M, ← log_monomial w.positive ht]
  apply add_le_add_left
  have hb : ∀ j, log (t/w.u j) ≤ beta (t/w.u j) :=
    fun j => (le_max_left _ _).trans (lp_beta (div_pos ht (w.positive j))).1
  by_cases hj : i ≤ k-1
  · apply (sum_le_sum fun j _ => hb j).trans
    exact sum_le_sum_of_subset_of_nonneg (range_mono hj)
      (fun j _ _ => beta_nonneg (div_pos ht (w.positive j)))
  have hki : i = k-1+1 := by omega
  rw [hki, sum_range_succ]
  apply (add_le_of_nonpos_right (log_nonpos (div_pos ht (w.positive (k-1))).le
    ((div_le_one (w.positive _)).mpr h))).trans
  exact sum_le_sum fun j _ => hb j

lemma upper_log_test {t : ℝ} (ht : 0 < t) {k i : ℕ} (hk : 0 < k)
    (hi : i ≤ k) (h : t ≤ w.u (k-1)) :
    k * log t - w.K t ≤ log (w.M i * w.level k ^ (k-i)) := by
  have hb := w.lower_by_index ht hi h
  have hl := w.level_pos hk
  have hdiv := div_pos ht hl
  have hratio : ((k-i:ℕ):ℝ) * log (t/w.level k) ≤ t*w.R (k-1) := by
    calc
      _ ≤ (k:ℝ) * (t/w.level k) :=
        mul_le_mul_of_nonneg_left
          ((log_le_sub_one_of_pos hdiv).trans (by linarith))
          (Nat.cast_nonneg (k-i)) |>.trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hdiv.le)
      _ = _ := by
        have hp := w.R_pos (k-1)
        rw [level]
        field_simp
  rw [log_div ht.ne' hl.ne', Nat.cast_sub hi] at hratio
  rw [log_mul (w.M_pos _).ne' (pow_pos hl _).ne', log_pow, Nat.cast_sub hi]
  linarith only [hb, hratio]

theorem dual_test {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    k * log t - w.K t ≤ log (w.L k) := by
  obtain ⟨i,hi,he⟩ := least_spec k (fun i => w.M i * w.level k ^ (k-i))
  change w.L k = _ at he
  rw [he]
  rcases le_total t (w.u (k-1)) with h|h
  · exact w.upper_log_test ht hk hi h
  exact (w.K_clip ht hk h).trans (w.upper_log_test (w.positive _) hk hi le_rfl)

end Weight

end MixedWhitney
