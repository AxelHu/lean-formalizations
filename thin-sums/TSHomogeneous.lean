import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ThinSums.Homogeneous

/-- The scaled Gram determinant. The common factor for inner products
    of the two planar basis vectors is 25/9. -/
theorem gram (s t : ℝ) :
    (25/9)^2 * ((1-8/5*s+2*s^2)*(1-8/5*t+2*t^2) -
      (-4/5+s+t-8/5*s*t)^2) =
      25/9 * (1 + 25/9*(s-t)^2 + 4*s^2*t^2) := by ring

theorem linear_bound (s t : ℝ) :
    (5/3)^2 ≤ (25/9)^2 * ((1-8/5*s+2*s^2)*(1-8/5*t+2*t^2) -
      (-4/5+s+t-8/5*s*t)^2) := by
  rw [gram]
  nlinarith [sq_nonneg (s-t), sq_nonneg (s*t)]

def first (x y : ℝ) := (9*x^3+3*x*y^2)/10
def second (x y : ℝ) := -(27*x^2*y+y^3)/10

def output (a x y : ℝ) :=
  ((x + a*first x y, y + a*second x y), (a*first x y, a*second x y))

def normSq (a x y : ℝ) :=
  (x+a*first x y)^2 + (y+a*second x y)^2 + (a*first x y)^2 + (a*second x y)^2

def innerTerm (x y : ℝ) := x * first x y + y * second x y
def squareTerm (x y : ℝ) := (first x y)^2 + (second x y)^2

def boundary (a l m : ℝ) := 1 - 2*a*l + (8*l^2 - 2*m - 1/100)*a^2

def profile (a l m t : ℝ) := t + 2*a*l*t^2 + 2*a^2*m*t^3

/-- Writing the parameter change using any square root of ten makes the
    legality of the two separate cubic terms an exact polynomial identity. -/
theorem split_formula (d X Y : ℝ) (hd : d^2 = 10)
    (x y : ℝ) (hx : x = (3*X+Y)/d) (hy : y = (3*X-Y)/d) :
    (d/6*(x+y) = X ∧ d/2*(x-y) = Y) ∧
    (d/6*(x^3+y^3) = first X Y ∧ d/2*(y^3-x^3) = second X Y) := by
  have hd0 : d ≠ 0 := by intro h; rw [h] at hd; norm_num at hd
  rw [hx, hy]
  unfold first second
  constructor
  · constructor <;> field_simp <;> ring
  · constructor
    · field_simp
      ring_nf
      rw [hd]
      ring
    · field_simp
      ring_nf
      rw [hd]
      ring

theorem scale (a d x y : ℝ) :
    output a (d*x) (d*y) = d • output (a*d^2) x y := by
  ext <;> simp [output, first, second] <;> ring

theorem scale_norm (a d x y : ℝ) :
    normSq a (d*x) (d*y) = d^2 * normSq (a*d^2) x y := by
  unfold normSq first second
  ring

theorem norm_profile (a d x y : ℝ) (hu : x^2 + y^2 = 1) :
    normSq a (d*x) (d*y) = profile a (innerTerm x y) (squareTerm x y) (d^2) := by
  rw [scale_norm]
  unfold normSq profile innerTerm squareTerm
  linear_combination d^2 * hu

end ThinSums.Homogeneous
