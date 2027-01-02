import BZSingleCap

/-! # A summable one-step bound at all geometric levels -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem caps_step (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    {δ y e : ℝ} (hd : 0 ≤ δ) (hy : 0 ≤ y) (he : 0 ≤ e)
    (h : y ≤ avg z + e) (m : ℕ) :
    caps δ m y ≤ avg (fun i => caps δ m (z i)) + m*e +
        2 * (Fintype.card ι:ℝ) * avg (fun i => |z i-y|) := by
  have hn := avg_nn (fun i => abs_nonneg (z i - y))
  have hc : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  rcases hy.eq_or_lt with rfl|hp
  · have h0 : ∀ i, 0 ≤ caps δ m (z i) :=
      fun i => sum_nonneg fun j _ => le_min (hz i) (cut_nonneg hd j)
    rw [caps_tiny hd hd,mul_zero]
    exact add_nonneg (add_nonneg (avg_nn h0) (by positivity)) (by positivity)
  have h1 := sum_le_sum (s := range m)
    (fun j _ => cap_step z hz (cut_nonneg hd j) hy he h)
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_const,
    card_range,nsmul_eq_mul,← sum_mul] at h1
  have h2 := avg_sum (range m) (fun j i => min (z i) (cut δ j))
  rw [← h2] at h1
  have small := mul_le_mul_of_nonneg_right (small_sum hc hy hd m) hn
  refine le_of_mul_le_mul_left ?_ hp
  unfold caps
  linarith

end BoxRank
