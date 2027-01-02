import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ThinSums.Cubic

def poly (x : ℝ) := 8 * x ^ 3 - 3 * x

def normSq (a x y : ℝ) :=
  x ^ 2 + y ^ 2 + (x - a * poly y) ^ 2 + (y + a * poly x) ^ 2

def radius (a s : ℝ) := 1 - a * s + (2 * s ^ 2 - 3 / 4) * a ^ 2

def correction (r x y : ℝ) := (4 * r - 1) ^ 2 - 192 * x ^ 2 * y ^ 2

/-- Gram determinant of all possible linear readings. -/
theorem gram (s t : ℝ) :
    (2 + s ^ 2) * (2 + t ^ 2) - (s + t) ^ 2 =
    4 + (s - t) ^ 2 + (s * t) ^ 2 := by ring

theorem linear_minimum (s t : ℝ) :
    4 ≤ (2 + s ^ 2) * (2 + t ^ 2) - (s + t) ^ 2 := by
  rw [gram]
  linarith [sq_nonneg (s - t), sq_nonneg (s * t)]

/-- The first-order cross term is a fourth angular harmonic. -/
theorem norm_identity (a x y s r : ℝ) (hr : r = 2 * (x ^ 2 + y ^ 2))
    (hs : r ^ 2 * s = 16 * x * y * (x ^ 2 - y ^ 2)) :
    normSq a x y =
      r + a * (r ^ 2 * s) + a ^ 2 / 2 * (1 + (r - 1) * correction r x y) := by
  rw [hs, hr]
  unfold normSq poly correction
  ring

theorem correction_bound (x y r : ℝ) (hr : r = 2 * (x ^ 2 + y ^ 2))
    (hr2 : r ≤ 2) : |correction r x y| ≤ 50 := by
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have h1 : (4 * r - 1) ^ 2 ≤ 49 := by nlinarith
  have h2 : 192 * x ^ 2 * y ^ 2 ≤ 48 := by
    have ha : x ^ 2 + y ^ 2 ≤ 1 := by linarith
    have hb : (x ^ 2 + y ^ 2) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg x, sq_nonneg y]
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  unfold correction
  rw [abs_le]
  constructor
  · linarith [sq_nonneg (4*r-1)]
  · linarith [show 0 ≤ 192 * x ^ 2 * y ^ 2 by positivity]

theorem radius_error (a s : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/1000) (hs : |s| ≤ 1) :
    |radius a s - 1| ≤ 2 * a := by
  have hs' := abs_le.mp hs
  have hu : |2*s^2 - 3/4| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [hs'.1, hs'.2]
  unfold radius
  rw [show 1 - a*s + (2*s^2 - 3/4)*a^2 - 1 = -(a*s) + (2*s^2 - 3/4)*a^2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (sq_nonneg a)]
  nlinarith [mul_le_mul_of_nonneg_left hs ha, mul_le_mul_of_nonneg_right hu (sq_nonneg a)]

end ThinSums.Cubic
