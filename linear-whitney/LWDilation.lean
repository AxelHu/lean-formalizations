import LWEndpointGrowth

/-!
A gain starting at every prescribed dilation. Finite iteration yields the full
Roumieu obstruction.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Compression

open Real

/-- Squeezing the argument of the integrated associated function
only pays a proportional fraction of the excess. -/
lemma beta_compress {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hr' : r ≤ 1) :
    beta (r*x) ≤ lp x + r*min 1 x := by
  rcases le_total x 1 with h|h
  · rw [beta_small (mul_le_one₀ hr' hx.le h),lp_small hx h,min_eq_right h,zero_add]
  rw [lp_large h,min_eq_left h,mul_one]
  have hh := beta_tangent (mul_pos hr hx) hr
  rw [beta_small hr',log_mul hr.ne' hx.ne',add_sub_cancel_left] at hh
  exact (le_trans hh (add_le_add_right (mul_le_of_le_one_left
    (log_nonneg h) (min_le_left _ _)) _)).trans_eq (add_comm _ _)

theorem compress (w : Weight) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (hr' : r ≤ 1) :
    w.K (r*t) ≤ w.omegaFn t + r*excess w t := by
  have he := (excess_series w ht).mul_left r
  apply hasSum_le _ (w.beta_summable (mul_pos hr ht)).hasSum
    ((w.lp_summable ht).hasSum.add he)
  intro i
  rw [mul_div_assoc]
  exact beta_compress (div_pos ht (w.positive i)) hr hr'

namespace Exponentials
variable {g : Exponentials} {w : Weight} {L δ a B : ℝ}

lemma Reach.uniform (h : g.Reach w δ) (hb : g.estimate w L a B)
    {n : ℕ} (hn : 0 < n) (j : ℕ) :
    exp (δ*n)*w.u (n-1)^j ≤
      2*B*exp (w.K (w.u (n-1)/L))*(a*exp (2*δ))^j*w.M j := by
  obtain ⟨hδ,h⟩ := h
  obtain ⟨_,ha,hB,hg⟩ := hb
  let t := w.u (n-1)
  have ht : 0 < t := w.positive _
  have hm := w.M_pos j
  rcases le_total (2*j) n with hj|hj
  · obtain ⟨x,hx,hu⟩ := h n hn j hj
    apply hu.trans
    apply (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hg t ht j x hx)) (by norm_num : (0:ℝ) ≤ 2)).trans
    have h1 : a ≤ a*exp (2*δ) :=
      le_mul_of_one_le_right ha.le (one_le_exp (by positivity))
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    gcongr
  have h0 := (g.positive t ht j).trans ((le_abs_self _).trans
    (hg t ht j 0 (left_mem_Icc.mpr zero_le_one)))
  have he : exp (δ*n) ≤ exp (2*δ)^j := by
    rw [← exp_nat_mul,exp_le_exp]
    have hj' : (n:ℝ) ≤ 2*j := by exact_mod_cast hj
    linarith only [mul_le_mul_of_nonneg_left hj' hδ.le]
  apply (mul_le_mul he h0 (pow_pos ht _).le (by positivity)).trans
  rw [mul_pow]
  let Y := B*exp (w.K (t/L))*(a^j*exp (2*δ)^j)*w.M j
  have hy : 0 ≤ Y := by unfold Y; positivity
  calc
    _ = Y := by unfold Y; ring
    _ ≤ 2*Y := by linarith only [hy]
    _ = _ := by unfold Y t; ring
end Exponentials

end Compression

section OneDrop

open Real
namespace Exponentials
variable {g : Exponentials} {w : Weight} {L δ a B : ℝ}

lemma Reach.omega (h : g.Reach w δ) (hb : g.estimate w L a B)
    {n : ℕ} (hn : 0 < n) :
    δ*n+w.omegaFn (w.u (n-1)/(a*exp (2*δ))) ≤
      log (2*B)+w.K (w.u (n-1)/L) := by
  have ht := w.positive (n-1)
  have ha := hb.2.1
  have hB := hb.2.2.1
  rw [add_comm,← le_sub_iff_add_le]
  apply w.omega_le (by positivity)
  intro j
  have hm := w.M_pos j
  have he := h.uniform hb hn j
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (exp_pos _).ne'
    (by positivity),log_exp,log_pow,log_mul (by positivity) hm.ne',
    log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity)
      (exp_pos _).ne',log_exp] at he
  rw [log_div ht.ne' (by positivity)]
  linarith only [he]

/-- A fixed positive drop in the associated function can be forced
starting at any input dilation. The constants depend on that dilation. -/
def Drops (w : Weight) (δ : ℝ) :=
  0 < δ ∧ ∀ D : ℝ, 1 ≤ D → ∃ H C : ℝ, 1 ≤ H ∧ 0 ≤ C ∧
    ∀ n : ℕ, 0 < n → δ*n + w.omegaFn (w.u (n-1)/H) ≤ w.omegaFn (w.u (n-1)/D)+C

theorem forward.drops (hg : g.forward w) : ∃ δ, Drops w δ := by
  obtain ⟨δ,hδ⟩ := hg.reach
  obtain ⟨C,hC,hc⟩ := hg.strong
  have hd := hδ.1
  have hcp := zero_lt_one.trans_le hC
  let r := min 1 (δ/2/(1+C))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := min_le_left _ _
  have hs : r*(1+C) ≤ δ/2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ/2,by positivity,?_⟩
  intro D hD
  have hdp := zero_lt_one.trans_le hD
  obtain ⟨a,B,hb⟩ := hg (D/r) (by positivity)
  have ha := hb.2.1
  refine ⟨max 1 (a*exp (2*δ)),|log (2*B)|,le_max_left _ _,abs_nonneg _,?_⟩
  intro n hn
  let t := w.u (n-1)
  have ht : 0 < t := w.positive _
  have hv : excess w (t/D) ≤ (1+C)*n := by
    apply (excess_tail w (div_pos ht hdp) (n-1)).trans
    have he := mul_le_mul_of_nonneg_right (div_le_self ht.le hD) (w.R_pos (n-1)).le
    have hk : t*w.R (n-1) ≤ C*n := Strong.at_index hc hn
    have hj : (↑(n-1:ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    linarith only [he,hk,hj]
  have hn' : r*excess w (t/D) ≤ δ/2*n := by
    apply (mul_le_mul_of_nonneg_left hv hr.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
  have hu := compress w (div_pos ht hdp) hr hr'
  have hl := hδ.omega hb hn
  have hm := w.omega_mono (v := w) (fun _ => le_rfl)
    (by positivity : 0 < t/max 1 (a*exp (2*δ)))
    (div_le_div_of_nonneg_left ht.le (by positivity) (le_max_right _ _))
  rw [show r*(t/D) = t/(D/r) by field_simp] at hu
  unfold t at *
  linarith only [hn',hu,hl,hm,le_abs_self (log (2*B))]

end Exponentials

end OneDrop

section Iterate

open Real
namespace Exponentials

variable {w : Weight} {δ : ℝ}

theorem Drops.repeat_drop (h : Drops w δ) (l : ℕ) :
    ∃ H C, 1 ≤ H ∧ 0 ≤ C ∧
      ∀ n : ℕ, 0 < n → l*δ*n + w.omegaFn (w.u (n-1)/H) ≤ w.omegaFn (w.u (n-1))+C := by
  induction l with
  | zero => exact ⟨1,0,le_rfl,le_rfl,by simp⟩
  | succ l ih =>
    obtain ⟨D,A,hD,hA,hu⟩ := ih
    obtain ⟨H,B,hH,hB,hv⟩ := h.2 D hD
    refine ⟨H,A+B,hH,add_nonneg hA hB,?_⟩
    intro n hn
    rw [Nat.cast_succ]
    linarith only [hu n hn,hv n hn]

theorem Drops.arbitrary (h : Drops w δ) (K : ℝ) :
    ∃ H C, 1 ≤ H ∧ 0 ≤ C ∧
      ∀ n : ℕ, 0 < n → K*n + w.omegaFn (w.u (n-1)/H) ≤ w.omegaFn (w.u (n-1))+C := by
  obtain ⟨l,hl⟩ := exists_nat_gt (K/δ)
  obtain ⟨H,C,hH,hC,hu⟩ := h.repeat_drop l
  refine ⟨H,C,hH,hC,?_⟩
  intro n hn
  exact (add_le_add_left (mul_le_mul_of_nonneg_right
    ((div_lt_iff₀ h.1).mp hl).le (Nat.cast_nonneg n)) _).trans (hu n hn)

lemma Drops.coefficients (h : Drops w δ) {b : ℝ} (hb : 0 < b) :
    ∃ H C, 1 ≤ H ∧ 1 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ i ≤ n,
      b^n*w.M n ≤ C * H^i * w.M i * w.u (n-1)^(n-i) := by
  obtain ⟨H,C,hH,hC,hu⟩ := h.arbitrary (log b)
  have hp := zero_lt_one.trans_le hH
  refine ⟨H,exp C,hH,one_le_exp hC,?_⟩
  intro n hn i hi
  have ht := w.positive (n-1)
  have hm := w.M_pos n
  have hm' := w.M_pos i
  have he := w.omega_upper (div_pos ht hp) i
  rw [log_div ht.ne' hp.ne'] at he
  have hx := hu n hn
  rw [nth_contact w hn] at hx
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
    hm.ne',log_pow,log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) hm'.ne',log_mul (by positivity) (by positivity),log_exp,log_pow,
    Nat.cast_sub hi]
  linarith only [he,hx]

/-- Roumieu necessity using only exponential probes from one side. -/
theorem forward.criterion {g : Exponentials} (hg : g.forward w) :
    R w.M w := by
  obtain ⟨δ,hδ⟩ := hg.drops
  obtain ⟨D,hD,hd⟩ := hg.strong
  have dp := zero_lt_one.trans_le hD
  intro b hb
  have bp := zero_lt_one.trans_le hb
  obtain ⟨H,C,hH,hC,hu⟩ := hδ.coefficients (mul_pos bp dp)
  have hp := zero_lt_one.trans_le hH
  have cp := zero_lt_one.trans_le hC
  refine ⟨H,C,hH,hC,?_⟩
  intro n hn i hi
  have hv : w.u (n-1) ≤ D*w.level n := by
    rw [Weight.level,← mul_div_assoc,le_div_iff₀ (w.R_pos _)]
    exact Strong.at_index hd hn
  have hx := hu n hn i hi
  have hm := w.M_pos i
  have hl := w.level_pos hn
  rw [mul_pow,mul_right_comm] at hx
  apply (mul_le_mul_iff_left₀ (pow_pos dp n)).mp
  apply hx.trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (w.positive _).le hv (n-i)) (by positivity : 0 ≤ C*H^i*w.M i)).trans
  rw [mul_pow,mul_comm (D^(n-i)),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (Nat.sub_le n i)) (by positivity)

end Exponentials

end Iterate

end MixedWhitney.Linear
