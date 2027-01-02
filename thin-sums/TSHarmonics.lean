import TSHomogeneousBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace ThinSums.Homogeneous

lemma two_four (t : ℝ) : cos (4*t) = 2*cos (2*t)^2 - 1 := by
  rw [show 4*t = 2*(2*t) by ring, cos_two_mul (2*t)]

lemma two_six (t : ℝ) : cos (6*t) = 4*cos (2*t)^3 - 3*cos (2*t) := by
  rw [show 6*t = 3*(2*t) by ring, cos_three_mul (2*t)]

lemma four_eight (t : ℝ) : cos (8*t) = 2*cos (4*t)^2 - 1 := by
  rw [show 8*t = 2*(4*t) by ring, cos_two_mul (4*t)]

lemma harmonic_inner (t : ℝ) :
    innerTerm (cos t) (sin t) = cos (2*t)/2 + 2*cos (4*t)/5 := by
  have he (x y : ℝ) :
      innerTerm x y = (9*(x^2)^2-24*x^2*y^2-(y^2)^2)/10 := by
    unfold innerTerm first second
    ring
  rw [he, show sin t ^ 2 = 1 - cos t ^ 2 by linarith [sin_sq_add_cos_sq t],
    two_four, cos_two_mul t]
  ring

lemma harmonic_square (t : ℝ) :
    squareTerm (cos t) (sin t) =
      157/200 + 3*cos (2*t)/5 - 3*cos (4*t)/8 - cos (6*t)/5 := by
  have he (x y : ℝ) :
      squareTerm x y =
        (x^2 * (9*x^2+3*y^2)^2 + y^2 * (27*x^2+y^2)^2)/100 := by
    unfold squareTerm first second
    ring
  rw [he, show sin t ^ 2 = 1 - cos t ^ 2 by linarith [sin_sq_add_cos_sq t],
    two_four, two_six, cos_two_mul t]
  ring

def radial (a t : ℝ) :=
  boundary a (innerTerm (cos t) (sin t)) (squareTerm (cos t) (sin t))

theorem harmonic_expansion (a t : ℝ) :
    radial a t =
      (1+3*a^2/50) + (-a + 2/5*a^2)*cos (2*t) +
        (-4/5*a + 7/4*a^2)*cos (4*t) + 2*a^2*cos (6*t) +
        16/25*a^2*cos (8*t) := by
  unfold radial boundary
  rw [harmonic_inner, harmonic_square, four_eight, two_four, two_six]
  ring

lemma inner_bound (t : ℝ) : |innerTerm (cos t) (sin t)| ≤ 1 := by
  rw [harmonic_inner, abs_le]
  constructor <;> linarith [cos_le_one (2*t), neg_one_le_cos (2*t),
    cos_le_one (4*t), neg_one_le_cos (4*t)]

lemma square_bounds (t : ℝ) :
    0 ≤ squareTerm (cos t) (sin t) ∧ squareTerm (cos t) (sin t) ≤ 4 := by
  constructor
  · unfold squareTerm
    positivity
  · rw [harmonic_square]
    linarith [cos_le_one (2*t), neg_one_le_cos (4*t), neg_one_le_cos (6*t)]

theorem radial_bounds {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/1000000) (t : ℝ) :
    0 < radial a t ∧ radial a t ≤ 2 :=
  boundary_range ha hb (inner_bound t) (square_bounds t).1 (square_bounds t).2

end ThinSums.Homogeneous
