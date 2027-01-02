import WHSpike

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Weight
variable (w : Weight)

/-- A single nonnegative jet is enough. A positive monomial below
    the jet can be read off by propagating only an upper bound for
    the difference between the monomial and the function. -/
theorem positive_spike_bound {G : ℕ → ℝ → ℝ} {T h B a : ℝ} {n m : ℕ}
    (hB : 0 < B) (hh : 0 < h) (hT : 0 ≤ T) (ht : Tower G T)
    (hb : Bounds w G T B h) (ha : 0 ≤ a)
    (hmn : n ≤ m) (hz : ∀ j ≤ m, (if j=n then a else 0) ≤ G j 0)
    (hr : 4*h*T + w.R m ≤ w.R n) :
    Bounds w (spike n a) T (3*B) h := by
  obtain ⟨D,hD,hbD,j,hj,hmax⟩ := w.spike_max (T := T) hh n a
  have hz' (i : ℕ) (hi : i ≤ m) : spike n a i 0 - G i 0 ≤ 0 := by
    rw [spike_zero]; exact sub_nonpos.mpr (hz i hi)
  have hdiff : Bounds w (fun i t => spike n a i t - G i t) T (B+D) h := by
    intro i t hti
    apply (abs_difference (spike n a i t) (G i t)).trans
    exact (add_le_add (hbD i t hti) (hb i t hti)).trans_eq (by ring)
  have hm := w.M_pos j
  have hcost : 0 < h^j * w.M j := by positivity
  have hdb : D ≤ 3*B := by
    apply (mul_le_mul_iff_left₀ hcost).mp
    rw [hmax]
    rcases eq_or_lt_of_le hj with he|hl
    · subst j
      have hz0 : a ≤ G n 0 := by simpa using hz n hmn
      have ha' := hz0.trans ((le_abs_self _).trans (hb n 0 (left_mem_Icc.mpr hT)))
      rw [spike, if_pos le_rfl, mon, Nat.sub_self, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one, abs_of_nonneg ha]
      nlinarith [mul_pos hB hcost]
    have hd := w.prefix_decay (add_pos_of_pos_of_nonneg hB hD) hh (spike_diff ht n a)
      hdiff hz' hT hmn hr j
    have htop := hb j T (right_mem_Icc.mpr hT)
    have htwo : (2:ℝ)^j * 2 ≤ (2:ℝ)^n := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) hl
    have hcoef : (B+D)*2^j / (2:ℝ)^n ≤ (B+D)/2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact (le_of_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left htwo
        (by positivity))
    have hsmall := hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hh.le j)) hm.le)
    rw [abs_of_nonneg (spike_nonneg n j ha hT)] at hmax ⊢
    linarith only [hmax,(le_abs_self _).trans htop,hsmall]
  intro i t hi
  exact (hbD i t hi).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdb (pow_nonneg hh.le i)) (w.M_pos i).le)

end Weight

end MixedWhitney
