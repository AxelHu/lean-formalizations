import WHKernel

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open Real

/-- The logarithm of a monomial relative to the first k quotients. -/
theorem log_monomial {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (∑ i ∈ range k, log (t / u i)) =
      k * log t - log (∏ i ∈ range k, u i) := by
  rw [log_prod (fun i _ => (hu i).ne')]
  simp only [log_div ht.ne' (hu _).ne', sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul]

lemma lp_prefix {u : ℕ → ℝ} (hu : ∀ i, 0 < u i) (hm : Monotone u)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∃ j ≤ k, (∑ i ∈ range k, lp (t/u i)) =
      j * log t - log (∏ i ∈ range j, u i) := by
  induction k with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ k ih =>
    rcases le_total (u k) t with h|h
    · refine ⟨k+1,le_rfl,?_⟩
      rw [← log_monomial hu ht]
      refine sum_congr rfl fun i hi => lp_large ?_
      exact (one_le_div (hu i)).mpr ((hm (Nat.le_of_lt_succ (mem_range.mp hi))).trans h)
    obtain ⟨i,hi,he⟩ := ih
    refine ⟨i,by omega,?_⟩
    rw [sum_range_succ, lp_small (div_pos ht (hu k)) ((div_le_one (hu k)).mpr h),
      add_zero, he]

namespace Weight
variable (w : Weight)

def omegaFn (t : ℝ) : ℝ := ∑' i, lp (t/w.u i)
def K (t : ℝ) : ℝ := ∑' i, beta (t/w.u i)

lemma beta_summable {t : ℝ} (ht : 0 < t) : Summable fun i => beta (t/w.u i) := by
  apply Summable.of_nonneg_of_le (fun i => beta_nonneg (div_pos ht (w.positive i)))
    _ (w.summable.mul_left t)
  intro i
  exact (beta_le (div_pos ht (w.positive i))).trans_eq (by ring)

lemma lp_summable {t : ℝ} (ht : 0 < t) : Summable fun i => lp (t/w.u i) :=
  Summable.of_nonneg_of_le (fun _ => lp_nonneg _)
    (fun i => (lp_beta (div_pos ht (w.positive i))).1) (w.beta_summable ht)

lemma omega_nonneg (t : ℝ) : 0 ≤ w.omegaFn t :=
  tsum_nonneg fun _ => lp_nonneg _

lemma K_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ w.K t :=
  tsum_nonneg fun i => beta_nonneg (div_pos ht (w.positive i))

theorem omega_upper {t : ℝ} (ht : 0 < t) (k : ℕ) :
    k * log t - log (w.M k) ≤ w.omegaFn t := by
  rw [M, ← log_monomial w.positive ht]
  apply le_trans _ ((w.lp_summable ht).sum_le_tsum (range k)
    (fun _ _ => lp_nonneg _))
  exact sum_le_sum (fun i _ => le_max_left _ _)

theorem omega_le {t z : ℝ} (ht : 0 < t)
    (hz : ∀ k : ℕ, k * log t - log (w.M k) ≤ z) :
    w.omegaFn t ≤ z := by
  refine le_of_tendsto (w.lp_summable ht).tendsto_sum_tsum_nat
    (Eventually.of_forall fun k => ?_)
  obtain ⟨i,_,he⟩ := lp_prefix w.positive w.mono ht k
  exact he.trans_le (hz i)

lemma omega_mono {v : Weight} (h : ∀ i, v.M i ≤ w.M i)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    w.omegaFn s ≤ v.omegaFn t := by
  apply w.omega_le hs
  intro k
  apply le_trans _ (v.omega_upper (hs.trans_le hst) k)
  exact sub_le_sub (mul_le_mul_of_nonneg_left (log_le_log hs hst)
    (Nat.cast_nonneg _)) (log_le_log (v.M_pos k) (h k))

lemma omega_bound {t : ℝ} (ht : 0 < t) : w.omegaFn t ≤ t * w.R 0 := by
  have hs := (w.lp_summable ht).tsum_le_tsum
    (fun i => ((lp_beta (div_pos ht (w.positive i))).1.trans
       (beta_le (div_pos ht (w.positive i)))).trans_eq
        (show t/w.u i = t * (1/w.u i) by ring)) (w.summable.mul_left t)
  simpa only [omegaFn, R, add_zero, tsum_mul_left] using hs

lemma K_jump {t : ℝ} (ht : 0 < t) :
    w.omegaFn t ≤ 2*w.K t - w.K (2*t) ∧
      2*w.K t - w.K (2*t) ≤ w.omegaFn (2*t) := by
  have h1 := (w.beta_summable ht).mul_left 2
  have h2 := w.beta_summable (mul_pos (by norm_num : (0:ℝ)<2) ht)
  unfold K
  rw [← tsum_mul_left, ← h1.tsum_sub h2]
  constructor
  · apply (w.lp_summable ht).tsum_le_tsum _ (h1.sub h2)
    intro i
    rw [mul_div_assoc]
    exact (beta_jump (div_pos ht (w.positive i))).1
  · apply (h1.sub h2).tsum_le_tsum _ (w.lp_summable (by positivity))
    intro i
    rw [mul_div_assoc]
    exact (beta_jump (div_pos ht (w.positive i))).2

end Weight

end MixedWhitney
