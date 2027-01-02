import BZIteration

/-! # A quadratic test that detects a fully occupied triangle -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

def height (c x : ℝ) := max (x-c) 0

def shoulder (c x : ℝ) := (height c x)^2

def jump (δ x z : ℝ) : ℝ := if x+δ ≤ z then 1 else 0

theorem jump_nn (δ x z : ℝ) : 0 ≤ jump δ x z := by
  unfold jump
  split <;> norm_num

theorem height_nn (c x : ℝ) : 0 ≤ height c x := le_max_right _ _

theorem height_top {c x : ℝ} (hc : 0 ≤ c) (hx : x ≤ 1) : height c x ≤ 1 :=
  max_le (by linarith) zero_le_one

theorem shoulder_top {c x : ℝ} (hc : 0 ≤ c) (hx : x ≤ 1) : shoulder c x ≤ 1 :=
  pow_le_one₀ (height_nn c x) (height_top hc hx)

theorem shoulder_mono (c : ℝ) {z x : ℝ} (h : z ≤ x) : shoulder c z ≤ shoulder c x :=
  pow_le_pow_left₀ (height_nn c z) (max_le_max (sub_le_sub_right h _) le_rfl) 2

theorem shoulder_tangent (c x z : ℝ) :
    shoulder c z - shoulder c x ≤ 2 * height c x * (z-x) + |z-x|^2 := by
  have h1 : z-c ≤ height c x + (z-x) := by
    linarith [show x-c ≤ height c x from le_max_left _ _]
  have h2 : height c z ≤ |height c x + (z-x)| :=
    max_le (h1.trans (le_abs_self _)) (abs_nonneg _)
  have v := pow_le_pow_left₀ (height_nn c z) h2 2
  rw [sq_abs] at v
  rw [sq_abs]
  unfold shoulder
  linarith

theorem shoulder_near {x z c δ η : ℝ}
    (hl : z ≤ x+δ) (hz : |z-x| ≤ η) (m : ℕ) :
    m * (shoulder c z - shoulder c x) ≤
      2 * height c x * (m*δ - caps δ m (dip (x+δ) z)) +
      (m:ℝ)*η*|z-x| := by
  have eq : dip (x+δ) z = x+δ-z := max_eq_left (sub_nonneg.mpr hl)
  have u := caps_line δ m (dip (x+δ) z)
  rw [eq] at u ⊢
  have v := mul_le_mul_of_nonneg_left (shoulder_tangent c x z)
    (Nat.cast_nonneg (α := ℝ) m)
  have w := mul_le_mul_of_nonneg_left u (height_nn c x)
  have a := mul_le_mul_of_nonneg_left hz
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (abs_nonneg (z-x)))
  linarith

end BoxRank
