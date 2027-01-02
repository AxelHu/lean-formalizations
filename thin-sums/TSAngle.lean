import TSDisc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace ThinSums.Cubic

lemma polar_angle (d t : ℝ) :
    (2*d^2)^2 * sin (4*t) =
    16 * (d*cos t) * (d*sin t) * ((d*cos t)^2 - (d*sin t)^2) := by
  rw [show 4*t = 2*(2*t) by ring, sin_two_mul, sin_two_mul, cos_two_mul]
  linear_combination 16*d^4*sin t*cos t*(sin_sq_add_cos_sq t)

lemma polar_norm (d t : ℝ) :
    2*d^2 = 2*((d*cos t)^2 + (d*sin t)^2) := by
  linear_combination -2*d^2*(sin_sq_add_cos_sq t)

lemma sin_four_integral : ∫ t in (-π)..π, sin (4*t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left sin (show (4:ℝ) ≠ 0 by norm_num),
    integral_sin, mul_neg, cos_neg, sub_self, smul_zero]

lemma sin_four_sq_integral : ∫ t in (-π)..π, sin (4*t)^2 = π := by
  have h4 : sin (4*π) = 0 := by simpa using sin_nat_mul_pi 4
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2)
    (show (4:ℝ) ≠ 0 by norm_num), integral_sin_sq, mul_neg, sin_neg, h4, smul_eq_mul]
  ring

/-- The angular gain is exact; no limit or asymptotic remainder is used. -/
theorem radius_integral (a : ℝ) :
    (∫ t in (-π)..π, radius a (sin (4*t)) / 4) = π/2 * (1 + a^2/4) := by
  have hh {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-π) π :=
    hf.intervalIntegrable _ _
  simp only [radius, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (hh (by fun_prop)) (hh (by fun_prop)),
    intervalIntegral.integral_sub (hh (by fun_prop)) (hh (by fun_prop)),
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (hh (by fun_prop)) (hh (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    sin_four_integral, sin_four_sq_integral, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

end ThinSums.Cubic
