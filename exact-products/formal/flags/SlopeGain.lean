import BlockIncrease
import JumpBound

/-!
Raise the supporting slope of a quadratic by a truncated increment
whenever the current position lies in its inner interval.
-/

noncomputable section
namespace FlagRecovery.SmallBall
open Occupation

theorem local_gain {L R x : ℝ} (l : 0 ≤ L) (b : L ≤ R) (h : |x| ≤ R) (y : ℝ) :
    min (y^2) (L^2) ≤ cost R (x+y) - cost R x - 2*clip R x*y := by
  have e := at_center (R := R) (show |x| ≤ 2*R by linarith)
  let u := side y * min |y| L
  have hu : |u| ≤ L := by
    unfold u
    rw [abs_mul, unit, one_mul, abs_of_nonneg (le_min (abs_nonneg y) l)]
    exact min_le_right _ _
  have t := best (x+y) (u := x+u)
    (show |x+u| ≤ 2*R from (abs_add_le _ _).trans (by linarith))
  have d : u*y = min |y| L * |y| := by
    unfold u
    rw [mul_comm (side y), mul_assoc, side_mul]
  have g : u^2 = (min |y| L)^2 := by
    unfold u
    rw [mul_pow, ← sq_abs (side y), unit, one_pow, one_mul]
  have v : min (y^2) (L^2) ≤ 2*(u*y) - u^2 := by
    rw [d,g]
    rcases le_total |y| L with p|p
    · rw [min_eq_left p]
      linarith only [sq_abs y, min_le_left (y^2) (L^2)]
    · rw [min_eq_right p]
      nlinarith only [mul_le_mul_of_nonneg_left p l, min_le_right (y^2) (L^2)]
  change _ ≤ cost R (x+y) - trial x (clip R x) - _
  rw [e]
  unfold trial at t ⊢
  linarith only [v,t]

end FlagRecovery.SmallBall
