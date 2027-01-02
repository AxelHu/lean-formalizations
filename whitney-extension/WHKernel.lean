import WHWeight
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

/-- Positive part of the logarithm, and its integrated version. -/
def lp (x : ℝ) := max (Real.log x) 0
def beta (x : ℝ) := if x ≤ 1 then x else 1 + Real.log x

lemma lp_nonneg (x : ℝ) : 0 ≤ lp x := le_max_right _ _

lemma lp_small {x : ℝ} (hx : 0 < x) (h : x ≤ 1) : lp x = 0 :=
  max_eq_right (Real.log_nonpos hx.le h)

lemma lp_large {x : ℝ} (h : 1 ≤ x) : lp x = Real.log x :=
  max_eq_left (Real.log_nonneg h)

lemma beta_small {x : ℝ} (h : x ≤ 1) : beta x = x := if_pos h

lemma beta_large {x : ℝ} (h : 1 ≤ x) : beta x = 1 + Real.log x := by
  rcases eq_or_lt_of_le h with h|h
  · simp [← h, beta]
  exact if_neg (not_le.mpr h)

lemma lp_beta {x : ℝ} (hx : 0 < x) : lp x ≤ beta x ∧ beta x ≤ 1 + lp x := by
  rcases le_total x 1 with h|h
  · rw [beta_small h, lp_small hx h]
    exact ⟨hx.le,by linarith⟩
  rw [beta_large h, lp_large h]
  constructor <;> linarith

lemma beta_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ beta x :=
  (lp_nonneg _).trans (lp_beta hx).1

lemma beta_le {x : ℝ} (hx : 0 < x) : beta x ≤ x := by
  rcases le_total x 1 with h|h
  · exact (beta_small h).le
  rw [beta_large h]
  linarith [Real.log_le_sub_one_of_pos hx]

lemma beta_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : beta x ≤ beta y := by
  rcases le_total y 1 with h|h
  · rwa [beta_small h, beta_small (hxy.trans h)]
  rw [beta_large h]
  rcases le_total x 1 with h'|h'
  · linarith [beta_le hx, Real.log_nonneg h]
  rw [beta_large h']
  exact add_le_add_right (Real.log_le_log hx hxy) _

lemma log_two_sides : (1:ℝ)/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have hinv := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at hinv
  have hu := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  constructor <;> linarith

/-- Comparison with a discrete difference under doubling. -/
theorem beta_jump {x : ℝ} (hx : 0 < x) :
    lp x ≤ 2 * beta x - beta (2*x) ∧ 2 * beta x - beta (2*x) ≤ lp (2*x) := by
  rcases le_total 1 x with h|h
  · have h2 : 1 ≤ 2*x := by linarith
    rw [lp_large h, lp_large h2, beta_large h, beta_large h2,
      Real.log_mul (by norm_num) hx.ne']
    constructor <;> linarith [log_two_sides.1, log_two_sides.2]
  rw [lp_small hx h, beta_small h]
  have h2x : 0 < 2*x := by positivity
  rcases le_total (2*x) 1 with h2|h2
  · rw [lp_small h2x h2, beta_small h2]
    constructor <;> linarith
  rw [lp_large h2, beta_large h2]
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr h2x)
  rw [Real.log_inv] at hi
  have hlog : 2*x-1 ≤ (2*x) * Real.log (2*x) := by
    have hleft := mul_le_mul_of_nonneg_left hi h2x.le
    rw [mul_sub, mul_inv_cancel₀ h2x.ne'] at hleft
    linarith
  constructor
  · linarith [Real.log_le_sub_one_of_pos h2x]
  · nlinarith [Real.log_nonneg h2]

lemma beta_doubling {x : ℝ} (hx : 0 < x) : beta (2*x) ≤ beta x + 1 := by
  linarith [(lp_beta hx).2, (beta_jump hx).1]

end MixedWhitney
