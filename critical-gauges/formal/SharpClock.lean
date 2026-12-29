import SharpFloor
import SharpScales

/-!
## Change from the return clock to the original walk

Only the asymptotic clock speed and a bound on the oscillation in a
single excursion are used. The return times may be random and correlated
with every coordinate of the observed walk.
-/

noncomputable section
open Filter Topology
namespace FlagRecovery.Barrier.Passage.Sharp

theorem log_ratio {x y : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop atTop)
    (hy : Tendsto y atTop atTop) (hc : 0 < c)
    (h : Tendsto (fun n => x n / y n) atTop (𝓝 c)) :
    Tendsto (fun n => Real.log (x n) / Real.log (y n)) atTop (𝓝 1) := by
  have l := ((h.log hc.ne').div_atTop (Real.tendsto_log_atTop.comp hy)).add_const 1
  rw [zero_add] at l
  refine l.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0,hy.eventually_gt_atTop 1] with n a b
  simp only [Function.comp_apply,Real.log_div a.ne' (zero_lt_one.trans b).ne']
  rw [sub_div, div_self (Real.log_pos b).ne', sub_add_cancel]

theorem scale_ratio {u : ℕ → ℕ} {c : ℝ} (hu : Tendsto u atTop atTop) (hc : 0 < c)
    (rate : Tendsto (fun n : ℕ => (u n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => iteratedScale (u n) / iteratedScale n) atTop
      (𝓝 (Real.sqrt c)) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := hn.comp hu
  have l := log_ratio ht hn hc rate
  have ll := log_ratio (Real.tendsto_log_atTop.comp ht)
    (Real.tendsto_log_atTop.comp hn) zero_lt_one l
  have lim := (rate.mul ll).sqrt
  rw [mul_one] at lim
  refine lim.congr' ?_
  filter_upwards [hu.eventually large] with n p
  have hl : 0 < Real.log (Real.log (u n)) := Real.log_pos
    ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans p)).mpr p)
  simp only [iteratedScale, Function.comp_apply]
  rw [← Real.sqrt_div (by positivity : 0 ≤ 2 * (u n : ℝ) * Real.log (Real.log (u n)))]
  congr 1
  rw [mul_div_mul_comm, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem cover {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    {N m : ℕ} (h : t N ≤ m) : ∃ n ≥ N, t n ≤ m ∧ m < t (n+1) := by
  classical
  have q : ∃ n, N < n ∧ m < t n :=
    ((eventually_gt_atTop N).and (ht.eventually (eventually_gt_atTop m))).exists
  obtain ⟨hN,hm⟩ := Nat.find_spec q
  let n := Nat.find q - 1
  have ns : n + 1 = Nat.find q := by unfold n; omega
  refine ⟨n,by omega,?_,by rwa [ns]⟩
  rcases (show N ≤ n by omega).eq_or_lt with e | gt
  · rwa [← e]
  exact le_of_not_gt fun bad => Nat.find_min q (by omega : n < Nat.find q) ⟨gt,bad⟩

/-- Only downward oscillations between consecutive return times matter.
For a nonpositive lower limit one comparison at the *left* clock endpoint
suffices, even if the gaps are not bounded in advance. -/
def Downward (F : ℕ → ℝ) (t : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m, t n ≤ m → m < t (n+1) →
    F (t n) ≤ F m + ε * iteratedScale n

theorem Lower.clock {F : ℕ → ℝ} {t : ℕ → ℕ} {a c : ℝ} (ha : a ≤ 0)
    (ht : Tendsto t atTop atTop) (hc : 0 < c)
    (rate : Tendsto (fun n : ℕ => (t n : ℝ) / n) atTop (𝓝 c))
    (down : Downward F t)
    (h : Lower (fun n => F (t n) / iteratedScale n) a) :
    Lower (fun n => F n / iteratedScale n) (a / Real.sqrt c) := by
  have lim := scale_ratio ht hc rate
  have p := Real.sqrt_pos_of_pos hc
  constructor
  · intro b hb
    have neg := hb.trans_le (div_nonpos_of_nonpos_of_nonneg ha p.le)
    have gap := (lt_div_iff₀ p).mp hb
    let ε := (a - b * Real.sqrt c) / 3
    have he : 0 < ε := by unfold ε; linarith
    have small := (lim.const_mul b).eventually_lt_const
      (by unfold ε; linarith : b * Real.sqrt c < a - 2 * ε)
    have all := (((small.and (h.above (a-ε) (by linarith))).and
      (down ε he)).and (scale_pos.and (ht.eventually large)))
    obtain ⟨N,hN⟩ := eventually_atTop.1 all
    filter_upwards [eventually_ge_atTop (t N), scale_pos] with m hm pm
    obtain ⟨n,hn,left,right⟩ := cover ht hm
    obtain ⟨⟨⟨rat,lo⟩,osc⟩,pn,late⟩ := hN n hn
    rw [← mul_div_assoc] at rat
    have rightScale := mul_le_mul_of_nonpos_left (scale_le late left) neg.le
    exact (le_div_iff₀ pm).mpr (by
      linarith only [rightScale, (div_lt_iff₀ pn).mp rat, (le_div_iff₀ pn).mp lo,
        osc m left right])
  · intro b hb
    have gap := (div_lt_iff₀ p).mp hb
    obtain ⟨d,lo,hi⟩ := exists_between gap
    have late := (lim.const_mul b).eventually_const_lt hi
    apply ht.frequently
    refine ((h.near d lo).and_eventually
      (late.and (scale_pos.and (ht.eventually scale_pos)))).mono ?_
    rintro n ⟨l,ge,pn,pt⟩
    rw [← mul_div_assoc] at ge
    exact (div_le_iff₀ pt).mpr ((div_le_div_iff_of_pos_right pn).mp (l.trans ge.le))

end FlagRecovery.Barrier.Passage.Sharp
end
