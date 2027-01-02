import WHCharges

/-!
The excess over the associated function, order under comparison of weights,
and a dilation inequality.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Excess

open Real

/-- The excess of the integral over the associated function. -/
def excess (w : Weight) (t : ℝ) : ℝ := w.K t - w.omegaFn t

lemma beta_split {x : ℝ} (hx : 0 < x) : beta x - lp x = min 1 x := by
  rcases le_total x 1 with h|h
  · rw [beta_small h, lp_small hx h, min_eq_right h, sub_zero]
  · rw [beta_large h,lp_large h,min_eq_left h]
    ring

variable (w : Weight)

lemma excess_series {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => min 1 (t/w.u i)) (excess w t) := by
  have hs := (w.beta_summable ht).hasSum.sub (w.lp_summable ht).hasSum
  simpa only [beta_split (div_pos ht (w.positive _))] using hs

lemma excess_positive {t : ℝ} (ht : 0 < t) : 0 < excess w t := by
  rw [← (excess_series w ht).tsum_eq]
  exact (excess_series w ht).summable.tsum_pos
    (fun i => (lt_min zero_lt_one (div_pos ht (w.positive i))).le) 0
    (lt_min zero_lt_one (div_pos ht (w.positive 0)))

theorem excess_tail {t : ℝ} (ht : 0 < t) (n : ℕ) :
    excess w t ≤ n + t*w.R n := by
  have hs := (excess_series w ht).summable
  rw [← (excess_series w ht).tsum_eq, ← hs.sum_add_tsum_nat_add n]
  apply add_le_add
  · simpa using sum_le_sum (s := range n)
      (fun i _ => min_le_left (1:ℝ) (t/w.u i))
  · rw [Weight.R, ← tsum_mul_left]
    apply ((summable_nat_add_iff n).mpr hs).tsum_le_tsum _ ((w.tail_summable n).mul_left t)
    intro i
    exact (min_le_right _ _).trans_eq (by ring)

theorem excess_large {t : ℝ} {n : ℕ} (ht : w.u n ≤ t) : n ≤ excess w t := by
  have hx := (w.positive n).trans_le ht
  apply le_trans _ ((excess_series w hx).summable.sum_le_tsum (range n)
    (fun i _ => (lt_min zero_lt_one (div_pos hx (w.positive i))).le) |>.trans_eq
      (excess_series w hx).tsum_eq)
  rw [show (n:ℝ) = ∑ _i ∈ range n, (1:ℝ) by simp]
  apply sum_le_sum
  exact fun i hi => le_min le_rfl ((one_le_div (w.positive i)).mpr
    ((w.mono (mem_range.mp hi).le).trans ht))

theorem omega_attained {t : ℝ} (ht : 0 < t) :
    ∃ p : ℕ, w.omegaFn t = p*log t - log (w.M p) := by
  obtain ⟨n,hn⟩ := w.exists_tail (one_div_pos.mpr ht)
  have hl : t ≤ w.u n := by
    have he : 1/w.u n ≤ w.R n := by
      rw [w.R_decomp n]
      exact le_add_of_nonneg_right (w.R_pos _).le
    exact le_of_not_gt fun h => hn.not_ge ((one_div_le_one_div_of_le (w.positive n) h.le).trans he)
  obtain ⟨p,_,hp⟩ := lp_prefix w.positive w.mono ht n
  refine ⟨p,?_⟩
  rw [Weight.omegaFn, ← (w.lp_summable ht).sum_add_tsum_nat_add n, hp, Weight.M]
  suffices (∑' i, lp (t / w.u (i+n))) = 0 by rw [this,add_zero]
  rw [show (fun i => lp (t/w.u (i+n))) = (fun _ : ℕ => (0:ℝ)) from
    funext (fun i => lp_small (div_pos ht (w.positive _))
      ((div_le_one (w.positive _)).mpr (hl.trans (w.mono (Nat.le_add_left n i)))))]
  simp

end Excess

section Order

open Real

lemma beta_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    beta x ≤ beta y + min 1 x * (log x - log y) := by
  have haux {a : ℝ} (ha : 0 < a) : x ≤ a + x * (log x - log a) := by
    have h := log_le_sub_one_of_pos (div_pos ha hx)
    rw [log_div ha.ne' hx.ne'] at h
    have ht := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_sub x (a/x), mul_div_cancel₀ a hx.ne'] at ht
    linarith
  rcases le_total 1 x with hl|hl
  · rw [beta_large hl,min_eq_left hl]
    rcases le_total 1 y with h|h
    · rw [beta_large h]
      linarith
    · rw [beta_small h]
      linarith [log_le_sub_one_of_pos hy]
  · rw [beta_small hl,min_eq_right hl]
    rcases le_total y 1 with h|h
    · rw [beta_small h]
      exact haux hy
    · rw [beta_large h]
      have ht := haux zero_lt_one
      rw [log_one] at ht
      linarith [mul_le_mul_of_nonneg_right hl (log_nonneg h)]

/-- Ordered products suffice, the individual quotients may be unordered. -/
theorem integral_mono {u v : Weight} (h : ∀ i, v.M i ≤ u.M i) {t : ℝ} (ht : 0 < t) :
    u.K t ≤ v.K t := by
  let c := fun k => min 1 (t/u.u k)
  have hm (k : ℕ) : c (k+1) ≤ c k :=
    min_le_min le_rfl (div_le_div_of_nonneg_left ht.le (u.positive _)
      (u.mono (Nat.le_succ _)))
  have hn (k : ℕ) : log (v.M k) - log (u.M k) ≤ 0 :=
    sub_nonpos.mpr (log_le_log (v.M_pos _) (h k))
  have hs (k : ℕ) :
      ∑ i ∈ range k, beta (t/u.u i) ≤ (∑ i ∈ range k, beta (t/v.u i)) +
        c k * (log (v.M k) - log (u.M k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hx := beta_tangent (div_pos ht (u.positive k)) (div_pos ht (v.positive k))
      have he := mul_le_mul_of_nonpos_right (hm k) (hn (k+1))
      apply le_trans _ (add_le_add_right he _)
      rw [sum_range_succ, sum_range_succ, Weight.M_succ, Weight.M_succ,
        log_mul (v.M_pos _).ne' (v.positive _).ne',
        log_mul (u.M_pos _).ne' (u.positive _).ne']
      rw [log_div ht.ne' (u.positive _).ne',log_div ht.ne' (v.positive _).ne'] at hx
      unfold c at *
      linarith only [ih,hx]
  apply le_of_tendsto (u.beta_summable ht).tendsto_sum_tsum_nat
  refine Eventually.of_forall fun k => ?_
  apply (hs k).trans
  apply (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ c k from le_min zero_le_one (div_pos ht (u.positive _)).le) (hn k))).trans
  exact (v.beta_summable ht).sum_le_tsum (range k)
    (fun i _ => beta_nonneg (div_pos ht (v.positive _)))

end Order

section Inflate

open Real

/-- A tangent to the integrated associated function in logarithmic coordinates. -/
theorem integral_dilate (w : Weight) {t J : ℝ} (ht : 0 < t) (hj : 0 < J) :
    w.K t + log J * excess w t ≤ w.K (J*t) := by
  have hs := (w.beta_summable ht).hasSum.add ((excess_series w ht).mul_left (log J))
  apply hasSum_le _ hs (w.beta_summable (mul_pos hj ht)).hasSum
  intro i
  have hv := div_pos ht (w.positive i)
  have hk := beta_tangent hv (mul_pos hj hv)
  rw [log_mul hj.ne' hv.ne'] at hk
  rw [mul_div_assoc]
  linarith only [hk]

structure Gap (u v w : Weight) (t J L : ℝ) : Prop where
  uv : ∀ i, v.M i ≤ u.M i
  vw : ∀ i, w.M i ≤ v.M i
  time : 0 < t
  factor : Real.exp 64 ≤ J
  size : J ≤ L
  failure : w.omegaFn (L*t) < u.K t

namespace Gap
variable {u v w : Weight} {t J L : ℝ} (g : Gap u v w t J L)
include g

lemma J_pos : 0 < J := (exp_pos _).trans_le g.factor

lemma amp : 64 * excess u t ≤ excess v (J*t) := by
  have hj := g.J_pos
  have hl := g.time
  have h1 := v.omega_mono g.vw (mul_pos hj hl)
    (mul_le_mul_of_nonneg_right g.size hl.le)
  have h2 := integral_dilate u hl hj
  have h3 := integral_mono g.uv (mul_pos hj hl)
  have h4 : 64 ≤ log J := by simpa using log_le_log (exp_pos 64) g.factor
  have h5 := mul_le_mul_of_nonneg_right h4 (excess_positive u hl).le
  change _ ≤ v.K (J*t) - v.omegaFn (J*t)
  linarith only [h1,h2,h3,h5,g.failure]

lemma upper : v.K (J*t) - u.omegaFn t ≤ excess v (J*t) + excess u t := by
  have h1 := v.omega_mono g.vw (mul_pos g.J_pos g.time)
    (mul_le_mul_of_nonneg_right g.size g.time.le)
  unfold excess
  linarith only [h1,g.failure]

lemma real_upper {y : ℝ} (hy : 0 < y) (h : y ≤ L*t) :
    w.omegaFn y - u.omegaFn t ≤ excess u t := by
  exact sub_le_sub_right ((w.omega_mono (v := w) (fun _ => le_rfl) hy h).trans
    g.failure.le) _

end Gap

end Inflate

end MixedWhitney.Linear
