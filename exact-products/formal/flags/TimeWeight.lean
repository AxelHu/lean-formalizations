import RationalRemainder
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The next time parameter is s + 3V. Its loss is linear in a/V. -/

noncomputable section
namespace FlagRecovery.Barrier

variable {s V a : ℝ}

def slope (s x : ℝ) := 2*s*x/(s+x^2)^2
def upper (s x : ℝ) := 19*x^2/(8*(s+x^2)^2)
def lower (s x : ℝ) := s/(2*(s+x^2)^2)

theorem bounds (p : 1 ≤ s) (x : ℝ) :
    0 ≤ weight s x ∧ weight s x ≤ 1 ∧ |slope s x| ≤ 1 ∧
    0 ≤ upper s x ∧ upper s x ≤ 3 ∧ 0 ≤ lower s x ∧ lower s x ≤ 1 := by
  have sp : 0 < s := by linarith
  have d : s ≤ s+x^2 := le_add_of_nonneg_right (sq_nonneg _)
  have c : s+x^2 ≤ (s+x^2)^2 := by nlinarith only [p,d]
  unfold weight slope upper lower
  refine ⟨by positivity, (div_le_one (by positivity)).mpr d, ?_, by positivity, ?_,
    by positivity, ?_⟩
  · rw [abs_div, abs_of_pos (by positivity : 0 < (s+x^2)^2),
      div_le_iff₀ (by positivity), one_mul, abs_mul, abs_of_pos (by positivity : 0 < 2*s)]
    linarith only [sq_nonneg (|x|-1), sq_abs x, p, mul_le_mul_of_nonneg_left
      (show 2*|x| ≤ s+x^2 by linarith only [p,sq_nonneg (|x|-1),sq_abs x]) sp.le,
      mul_le_mul_of_nonneg_right d (show 0 ≤ s+x^2 by positivity)]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [c,sp,sq_nonneg x]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [c,d,sp]

theorem decrease (p : 0 < s) (h : 64*V ≤ s) (a₀ : 0 < a) (v : a ≤ V) (x : ℝ) :
    weight s x + upper s x * V - lower s x * a ≤
      (1-a/(2*(s+3*V))) * weight (s+3*V) x := by
  have v₀ := a₀.trans_le v
  have b : 0 ≤ V * x^2 * (s+x^2-57*V) := by
    have g : 0 ≤ s+x^2-57*V := by linarith [sq_nonneg x]
    positivity
  have g := mul_nonneg (sub_nonneg.mpr v)
    (show 0 ≤ (s+x^2)*x^2 by positivity)
  unfold weight upper lower
  field_simp
  linarith only [b,g,show 0 ≤ V*a*s by positivity]

theorem decay (p : 0 < s) (a₀ : 0 < a) (v₀ : 0 < V) :
    1-a/(2*(s+3*V)) ≤ ((s+3*V)/(s+3*V+3*V)) ^ (a/(6*V)) := by
  have b : 0 < s+3*V := by positivity
  have h := Real.log_le_sub_one_of_pos (show 0 < (s+3*V+3*V)/(s+3*V) by positivity)
  rw [show (s+3*V+3*V)/(s+3*V)-1 = 3*V/(s+3*V) by field_simp; ring] at h
  rw [Real.rpow_def_of_pos (by positivity),
    ← inv_div (s+3*V+3*V) (s+3*V), Real.log_inv]
  apply le_trans (b := Real.exp (-(a/(2*(s+3*V))))) (by
    linarith only [Real.add_one_le_exp (-(a/(2*(s+3*V))))])
  rw [Real.exp_le_exp]
  have e : 3*V/(s+3*V) * (a/(6*V)) = a/(2*(s+3*V)) := by field_simp; ring
  linarith only [e, mul_le_mul_of_nonneg_right h (show 0 ≤ a/(6*V) by positivity)]

end FlagRecovery.Barrier
