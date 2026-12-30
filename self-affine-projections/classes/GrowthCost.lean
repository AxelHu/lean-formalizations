import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace FlagRecovery.Density
open Finset

/-! The cost of sustained growth along a filtration. No branching,
doubling or lower bound on a nonzero child mass is used. -/

namespace Growth
open Real

def cost (r : ℝ) := log r + 1 / r - 1
def rate (a : ℝ) := a + exp (-a) - 1
def slope (a : ℝ) := 1 - exp (-a)

theorem cost_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ cost r := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [log_inv] at h
  unfold cost
  rw [one_div]
  linarith

theorem rate_pos {a : ℝ} (ha : 0 < a) : 0 < rate a := by
  have h := add_one_lt_exp (neg_ne_zero.mpr ha.ne')
  unfold rate
  linarith

theorem slope_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ slope a :=
  sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))

theorem tangent (a : ℝ) {r : ℝ} (hr : 0 < r) :
    slope a * (log r - a) + rate a ≤ cost r := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a - log r)) (exp_pos (-a)).le
  rw [← exp_add, show -a + (a - log r) = -log r by ring, exp_neg (log r),
    exp_log hr] at h
  unfold slope rate cost
  rw [one_div]
  linarith

/-- Surplus at time n if the best later density is penalized at rate a.
The recursion uses a fixed integer horizon. -/
def surplus (x : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => max 0 (log (x (n+1) / x n) - a + surplus x a (n+1) k)

theorem surplus_nonneg (x : ℕ → ℝ) (a : ℝ) (n k : ℕ) :
    0 ≤ surplus x a n k := by
  cases k with
  | zero => exact le_rfl
  | succ => exact le_max_left _ _

theorem increment {x : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    {n k : ℕ} (hn : 0 < x n) (hs : 0 < x (n+1)) :
    (if 0 < surplus x a n (k+1) then rate a else 0) +
        slope a * surplus x a n (k+1) ≤
        cost (x (n+1) / x n) + slope a * surplus x a (n+1) k := by
  have hp := div_pos hs hn
  split
  next h =>
    rw [surplus] at h ⊢
    rw [max_eq_right (by exact (lt_max_iff.mp h).resolve_left (lt_irrefl _) |>.le)]
    linarith [tangent a hp]
  next h =>
    rw [le_antisymm (le_of_not_gt h) (surplus_nonneg _ _ _ _)]
    simpa using add_nonneg (cost_nonneg hp)
      (mul_nonneg (slope_nonneg ha) (surplus_nonneg x a (n+1) k))

end Growth
end FlagRecovery.Density
