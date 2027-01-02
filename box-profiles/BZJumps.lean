import BZProduct

/-! # Two ways to test a large upward jump -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

theorem other_shift {δ x x' : ℝ} (y y' : ℝ) (h : x+δ ≤ x')
    (he : 2 * (|x-y|+|x'-y'|) < δ) : y+δ/2 ≤ y' := by
  linarith [neg_le_abs (x-y),le_abs_self (x'-y')]

theorem jump_compare {δ : ℝ} (hd : 0 ≤ δ) (x x' y y' : ℝ) :
    δ^2 * jump δ x x' ≤ 2*δ*(|x-y|+|x'-y'|) + δ^2 * jump (δ/2) y y' := by
  have hg : 0 ≤ 2*δ*(|x-y|+|x'-y'|) := by positivity
  have hn := mul_nonneg (sq_nonneg δ) (jump_nn (δ/2) y y')
  by_cases h : x+δ ≤ x'
  · rw [show jump δ x x' = 1 from if_pos h]
    rcases lt_or_ge (2*(|x-y|+|x'-y'|)) δ with e|e
    · rw [show jump (δ/2) y y' = 1 from if_pos (other_shift y y' h e)]
      linarith
    linarith [mul_le_mul_of_nonneg_left e hd]
  rw [show jump δ x x' = 0 from if_neg h]
  linarith

theorem jump_axes {δ x x' y y' u v : ℝ} (hd : 0 ≤ δ)
    (hu : x' ≤ u) (hv : y' ≤ v) :
    δ^2 * jump δ x x' ≤ 2*δ*(|x-y|+|x'-y'|) + 2 * (height x u * height y v) := by
  have hg : 0 ≤ 2*δ*(|x-y|+|x'-y'|) := by positivity
  have hn := mul_nonneg (height_nn x u) (height_nn y v)
  by_cases h : x+δ ≤ x'
  · rw [show jump δ x x' = 1 from if_pos h]
    rcases lt_or_ge (2*(|x-y|+|x'-y'|)) δ with e|e
    · have a : δ ≤ height x u := le_trans (by linarith : δ ≤ u-x) (le_max_left _ _)
      have b : δ/2 ≤ height y v :=
        le_trans (by linarith [other_shift y y' h e] : δ/2 ≤ v-y) (le_max_left _ _)
      linarith [mul_le_mul a b (div_nonneg hd (by norm_num : (0:ℝ) ≤ 2))
        (height_nn _ _)]
    linarith [mul_le_mul_of_nonneg_left e hd]
  rw [show jump δ x x' = 0 from if_neg h]
  linarith

end BoxRank
