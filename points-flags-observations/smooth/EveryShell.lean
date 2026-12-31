import ExpectedMass

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

namespace Depth
variable (W : Depth)

theorem pay_tail (d b a : ℝ) (m : ℕ) :
    Real.exp (-W.target d b m) ≤ W.bill d b a m :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem pay_last {d b : ℝ} (h : b ≤ d) (a : ℝ) (m : ℕ) :
    Real.exp (-d * m) ≤ W.bill d b a m := by
  refine le_trans (Real.exp_le_exp.mpr ?_) (W.pay_tail _ _ _ _)
  have h₀ : (W.cut m : ℝ) ≤ m := by exact_mod_cast W.short m
  unfold target
  linarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr h)]

theorem pay_shell {d b a : ℝ} (h : b ≤ d) (ha : 0 ≤ a) (m k : ℕ) :
    Real.exp (-W.price d b a m (k+1)) ≤ W.bill d b a m := by
  by_cases hk : k < W.cut m
  · refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
    exact Finset.single_le_sum (f := fun i => Real.exp (-W.price d b a m (i+1)))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_range.mpr hk)
  refine le_trans (Real.exp_le_exp.mpr ?_) (W.pay_tail _ _ _ _)
  have h₀ : (W.cut m : ℝ) ≤ (↑(k+1 : ℕ) : ℝ) := by
    exact_mod_cast le_trans (le_of_not_gt hk) (Nat.le_succ k)
  unfold target price
  linarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr h),
    mul_nonneg ha (le_max_right ((m : ℝ) - (W.w (k+1))) 0)]

theorem pay_total {d b a ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (1 + (m : ℝ)) *
      (Real.exp ((ε/3)*m + (ε/3)*m) * W.bill d b a m) ≤ Real.exp (ε*m) * W.bill d b a m := by
  filter_upwards [absorb_linear (ε := ε/3) (K := 1) (by positivity)] with m hm
  rw [mul_one] at hm
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    ((Real.exp_pos _).le.trans (W.pay_tail _ _ _ _))
  refine (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end Depth
end FlagRecovery.Smooth
