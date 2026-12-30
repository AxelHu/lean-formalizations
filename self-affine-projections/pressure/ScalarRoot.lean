import SeriesStability
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Series


variable {R : Type*} [NormedField R]
  {N n m : ℕ} {q r d B₀ : ℝ} {B a : ℕ → R}

/-- The scalar equation and an exponential majorant on all pieces
    of length at least two. The first coefficient is unconstrained. -/
structure Root (a : ℕ → R) (d r : ℝ) : Prop where
  sum : HasSum a 1
  size : ∀ k > 0, ‖a k‖ ≤ d * r^k
  scale : 0 ≤ d
  decay : 0 ≤ r
  unit : r < 1

theorem geometric (h : 0 ≤ r) (h' : r < 1) (n : ℕ) :
    (∑ i ∈ range n, r^i) ≤ 1/(1-r) := by
  rw [le_div_iff₀ (sub_pos.mpr h'), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg h _)

theorem scalar_tail (h : Root a d r) (k : ℕ) :
    ‖deficit a k‖ ≤ d / (1-r) * r^(k+1) := by
  unfold deficit
  rw [norm_sub_rev]
  apply le_of_tendsto ((h.sum.tendsto_sum_nat.sub_const (∑ i ∈ range (k+1), a i)).norm)
  filter_upwards [Filter.eventually_ge_atTop (k+1)] with n hn
  rw [← sum_Ico_eq_sub a hn, sum_Ico_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  have each (i : ℕ) (_ : i ∈ range (n-(k+1))) :
      ‖a (k+1+i)‖ ≤ d * r^(k+1) * r^i := by
    rw [mul_assoc, ← pow_add]
    exact h.size _ (by omega)
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (geometric h.decay h.unit _)
    (mul_nonneg h.scale (pow_nonneg h.decay _))).trans_eq ?_
  ring

def slack (d r q : ℝ) := d / (1-r) * (r/q) * (1/(1-r/q))

theorem root_small (h : Root a d r) (hr : r < q) (hslack : slack d r q ≤ 1/2)
    (n : ℕ) : small a q n := by
  have hp := h.decay.trans_lt hr
  let D := d/(1-r)
  have each (k : ℕ) (_ : k ∈ range n) :
      ‖deficit a k‖ / q^(k+1) ≤ D * (r/q) * (r/q)^k := by
    refine (div_le_div_of_nonneg_right (scalar_tail h k) (pow_nonneg hp.le _)).trans_eq ?_
    rw [mul_div_assoc, ← div_pow, pow_succ', ← mul_assoc]
  unfold small
  apply le_trans _ hslack
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum, slack]
  have rp := div_nonneg h.decay hp.le
  exact mul_le_mul_of_nonneg_left (geometric rp ((div_lt_one hp).mpr hr) _)
    (mul_nonneg (div_nonneg h.scale (sub_pos.mpr h.unit).le) rp)

end Series

end FlagRecovery.Pressure
