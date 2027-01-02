import BZShoulder

/-! # Absorbing a large fall at the end of a block -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

theorem shoulder_far {x z c δ : ℝ} (hc : 0 ≤ c) (hx : x ≤ 1) (hd : 0 ≤ δ)
    (m : ℕ) (hz : z ≤ x) (hh : cut δ m ≤ |z-x|) :
    m * (shoulder c z - shoulder c x) ≤
      2 * height c x * (m*δ - caps δ m (dip (x+δ) z)) + 2*|z-x| := by
  have h1 := mul_le_mul_of_nonneg_left
    ((caps_top hd m (dip (x+δ) z)).trans hh) (height_nn c x)
  have h2 := mul_le_mul_of_nonneg_right (height_top hc hx) (abs_nonneg (z-x))
  have h3 := mul_nonneg (height_nn c x)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hd)
  have h4 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) m)
    (sub_nonpos.mpr (shoulder_mono c hz))
  linarith

theorem shoulder_leaf {x z c δ : ℝ} (hc : 0 ≤ c) (hx : x ≤ 1) (hz : z ≤ 1)
    (hd : 0 ≤ δ) (m : ℕ) :
    m * (shoulder c z - shoulder c x) ≤
      2 * height c x * (m*δ - caps δ m (dip (x+δ) z)) +
      ((m:ℝ)*cut δ m+2)*|z-x| + m * jump δ x z := by
  have h0 := abs_nonneg (z-x)
  have h1 := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (cut_nonneg hd m)) h0
  unfold jump
  split
  next hl =>
    have eq : dip (x+δ) z = 0 := max_eq_right (sub_nonpos.mpr hl)
    rw [eq,caps_tiny hd hd]
    have h2 := mul_nonneg (height_nn c x)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hd)
    have h3 := mul_le_mul_of_nonneg_left
      ((sub_le_self (shoulder c z) (show 0 ≤ shoulder c x from sq_nonneg _)).trans (shoulder_top hc hz))
      (Nat.cast_nonneg (α := ℝ) m)
    linarith
  next hl =>
    rcases le_total |z-x| (cut δ m) with near|far
    · linarith [shoulder_near (c := c) (le_of_not_ge hl) near m]
    have h2 := cut_lower hd m
    have h3 : z ≤ x := by
      by_contra! hn
      rw [abs_of_pos (sub_pos.mpr hn)] at far
      linarith
    linarith [shoulder_far hc hx hd m h3 far]

end BoxRank
