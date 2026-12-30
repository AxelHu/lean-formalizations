import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The part of a jump pointing away from the target is at most the
radius on a hit. This gives a defect independent of the offset,
using only a lower first absolute and an upper second moment.
-/

noncomputable section
namespace FlagRecovery.SmallBall

def side (z : ℝ) := if 0 ≤ z then (1:ℝ) else -1

theorem unit (z : ℝ) : |side z| = 1 := by
  unfold side
  split_ifs <;> simp

theorem side_mul (z : ℝ) : side z * z = |z| := by
  unfold side
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

variable {C R x z : ℝ}

theorem outward (h : |x+z| ≤ R) : |x| + side z * x ≤ 2*R := by
  obtain ⟨u,v⟩ := abs_le.mp h
  unfold side
  rcases abs_choice x with e|e <;> rw [e] <;> split_ifs <;> linarith

theorem close (c : 0 < C) (r : 0 < R) (x z : ℝ) :
    C*R * (|x| + side z * x) +
        (if |x+z| ≤ R then C^2*R^2 else 0) ≤
      x^2 + (2*C*R^2 + C^2*R^2) := by
  split_ifs with h
  · linarith only [mul_le_mul_of_nonneg_left (outward h) (mul_pos c r).le, sq_nonneg x]
  · have g := le_abs_self (side z*x)
    rw [abs_mul, unit, one_mul] at g
    nlinarith only [mul_le_mul_of_nonneg_left g (mul_pos c r).le, sq_nonneg (|x|-C*R),
      sq_abs x, show 0 ≤ 2*C*R^2 by positivity]

theorem far {D : ℝ} (r : 0 < R) (h : D*R ≤ |z|) (d : 2 ≤ D) :
    (if |x+z| ≤ R then (D*R)^2 else 0) ≤ 4*x^2 := by
  split_ifs with h₁
  · have a := abs_sub (x+z) x
    rw [add_sub_cancel_left] at a
    have g : D*R ≤ 2*|x| := by
      linarith only [a, h, h₁, mul_le_mul_of_nonneg_right d r.le]
    have t := pow_le_pow_left₀ (show 0 ≤ D*R from mul_nonneg (by linarith) r.le) g 2
    rw [mul_pow 2, sq_abs] at t
    norm_num at t
    exact t
  · positivity

end FlagRecovery.SmallBall
