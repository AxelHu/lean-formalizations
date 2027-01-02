import BZMean

/-! # Geometric levels and their total cost -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

def cut (δ : ℝ) (j : ℕ) := δ * 2^j

def caps (δ : ℝ) (m : ℕ) (y : ℝ) := ∑ j ∈ range m, min y (cut δ j)

def small (b y r : ℝ) : ℝ := if r < b*y then r else 0

theorem cut_nonneg {δ : ℝ} (h : 0 ≤ δ) (j : ℕ) : 0 ≤ cut δ j := by
  unfold cut
  positivity

theorem cut_lower {δ : ℝ} (h : 0 ≤ δ) (j : ℕ) : δ ≤ cut δ j :=
  le_mul_of_one_le_right h (one_le_pow₀ (by norm_num))

theorem cut_step (δ : ℝ) (j : ℕ) : cut δ (j+1) = 2 * cut δ j := by
  unfold cut
  rw [pow_succ]
  ring

theorem cut_sum {δ : ℝ} (h : 0 ≤ δ) (m : ℕ) :
    ∑ j ∈ range m, cut δ j ≤ cut δ m := by
  induction m with
  | zero => simpa [cut] using h
  | succ m ih =>
    rw [sum_range_succ,cut_step]
    linarith

theorem small_sum {b y δ : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) (h : 0 ≤ δ) (m : ℕ) :
    ∑ j ∈ range m, small b y (cut δ j) ≤ 2 * b * y := by
  induction m with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ m ih =>
    by_cases hm : cut δ m < b*y
    · refine le_trans (b := ∑ j ∈ range (m+1), cut δ j) ?_
        ((cut_sum h _).trans ?_)
      · exact sum_le_sum fun j _ => by
          unfold small
          split
          · exact le_rfl
          · exact cut_nonneg h j
      rw [cut_step]
      linarith
    · simpa only [sum_range_succ, show small b y (cut δ m) = 0 from
        if_neg hm, add_zero] using ih

theorem caps_top {δ : ℝ} (h : 0 ≤ δ) (m : ℕ) (y : ℝ) :
    caps δ m y ≤ cut δ m :=
  (sum_le_sum fun j _ => min_le_right y (cut δ j)).trans (cut_sum h m)

theorem caps_line (δ : ℝ) (m : ℕ) (y : ℝ) : caps δ m y ≤ m*y := by
  refine (sum_le_sum fun j (_ : j ∈ range m) => min_le_left y (cut δ j)).trans ?_
  simp

theorem caps_tiny {δ y : ℝ} (h : 0 ≤ δ) (hy : y ≤ δ) (m : ℕ) :
    caps δ m y = m*y := by
  have eq : ∀ j, min y (cut δ j) = y := fun j => min_eq_left (hy.trans (cut_lower h j))
  simp [caps,eq]

end BoxRank
