import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
An exact rational remainder. The estimate is global in the jump y.
A bounded fraction of the squared jump, capped at L², contributes
with the favourable sign even for laws of unbounded support.
-/

noncomputable section
namespace FlagRecovery.Barrier

def weight (s x : ℝ) := s / (s+x^2)
def square (s x t : ℝ) := (s-x*t)^2 / (s+t^2)

variable {s L : ℝ}

theorem remainder (p : 0 < s) (x y : ℝ) :
    weight s (x+y) = weight s x - (2*s*x/(s+x^2)^2)*y +
      y^2 * (x^2 - square s x (x+y)) / (s+x^2)^2 := by
  unfold weight square
  field_simp
  ring

theorem complement (p : 0 < s) (x t : ℝ) :
    s^2 ≤ (s+2*t^2) * (x^2 + square s x t) := by
  unfold square
  field_simp
  linarith only [sq_nonneg ((s+2*t^2)*x-s*t)]

theorem cap_denom (p : 0 < s) (x y L : ℝ) :
    min (y^2) (L^2) * (s+2*(x+y)^2) ≤ y^2*(s+4*x^2+4*L^2) := by
  have h := mul_le_mul_of_nonneg_left
    (show 2*(x+y)^2 ≤ 4*x^2+4*y^2 by linarith only [sq_nonneg (x-y)])
    (le_min (sq_nonneg y) (sq_nonneg L))
  linarith only [h,mul_le_mul_of_nonneg_right (min_le_left (y^2) (L^2))
    (show 0 ≤ s+4*x^2 by positivity),
    mul_le_mul_of_nonneg_right (min_le_right (y^2) (L^2)) (sq_nonneg y)]

theorem room (p : 0 < s) (h : 32*L^2 ≤ s) (x : ℝ) :
    (s/2 - 3*x^2/8) * (s+4*x^2+4*L^2) ≤ s^2 := by
  rcases le_total (s/2) (3*x^2/8) with e|e
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e)
      (by positivity)).trans (sq_nonneg _)
  have u := mul_le_mul_of_nonneg_left (show 4*L^2 ≤ s/8 by linarith only [h])
    (sub_nonneg.mpr e)
  linarith only [u,sq_nonneg (192*x^2-101*s),sq_nonneg s]

theorem retained (p : 0 < s) (h : 32*L^2 ≤ s) (x y : ℝ) :
    (s/2 - 3*x^2/8) * min (y^2) (L^2) ≤ y^2 * (x^2 + square s x (x+y)) := by
  have a : 0 ≤ x^2 + square s x (x+y) := by unfold square; positivity
  apply le_of_mul_le_mul_right _ (show 0 < s+4*x^2+4*L^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left (room p h x)
      (le_min (sq_nonneg y) (sq_nonneg L)),
    mul_le_mul_of_nonneg_left (complement p x (x+y))
      (le_min (sq_nonneg y) (sq_nonneg L)),
    mul_le_mul_of_nonneg_right (cap_denom p x y L) a]

theorem control (p : 0 < s) (h : 32*L^2 ≤ s) (x y : ℝ) :
    weight s (x+y) ≤ weight s x - (2*s*x/(s+x^2)^2)*y +
      (19*x^2/(8*(s+x^2)^2))*y^2 - (s/(2*(s+x^2)^2))*min (y^2) (L^2) := by
  rw [remainder p]
  rw [show weight s x - 2*s*x/(s+x^2)^2*y + 19*x^2/(8*(s+x^2)^2)*y^2 -
      s/(2*(s+x^2)^2)*min (y^2) (L^2) = weight s x - 2*s*x/(s+x^2)^2*y +
      ((19*x^2/8)*y^2 - s/2*min (y^2) (L^2))/(s+x^2)^2 by field_simp; ring]
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [retained p h x y,mul_le_mul_of_nonneg_left
    (min_le_left (y^2) (L^2)) (sq_nonneg x)]

end FlagRecovery.Barrier
