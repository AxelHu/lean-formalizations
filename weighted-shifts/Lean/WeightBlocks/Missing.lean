module
public import WeightBlocks.Moments

/-!
# One unvisited label with bounded entry cost
Only the strict deficit in total multiplicity matters. It can be one.
-/

@[expose] public section
namespace WeightBlocks.Deadline
open Finset

theorem entry_drop {u t T V : ℝ} {z : ℕ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hT : 0 ≤ T)
    (hv : V = t*u+(1-t)*T*z) (hb : z = 0 → 2*T ≤ u) :
    max (V-T) 0 - max (u-T) 0 ≤ (1-t)*T*(z-1:ℝ) := by
  have h₀ : 0 ≤ (1-t)*T := mul_nonneg (by linarith) hT
  by_cases hz : z = 0
  · have hu := hb hz
    rw [hz, Nat.cast_zero] at hv ⊢
    rw [max_eq_left (by linarith : 0 ≤ u-T)]
    rw [sub_le_iff_le_add]
    apply max_le
    · linarith only [hv,h₀,mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ u-2*T by linarith)]
    · linarith only [hu,mul_nonneg ht hT]
  have h₁ : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hc : 0 ≤ (1-t)*T*(z-1:ℝ) := mul_nonneg h₀ (by linarith)
  rw [sub_le_iff_le_add]
  apply max_le
  · have hj := le_max_left (u-T) 0
    have hk := le_max_right (u-T) 0
    linarith only [hv,mul_le_mul_of_nonneg_left hj ht,
      mul_nonneg (show 0 ≤ 1-t by linarith) hk]
  · exact add_nonneg hc (le_max_right _ _)

theorem missed {T : ℕ} (z : ℕ → ℕ) (W : ℕ → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht₁ : t < 1)
    (hW : W 0 ≤ T) (hrec : ∀ i < T, W (i+1) = t*W i+(1-t)*T*z i)
    (hs : ∑ i ∈ range T, z i < T) :
    ∃ i, i < T ∧ z i = 0 ∧ W i ≤ 2*T ∧ W (i+1) ≤ 2*t*T := by
  by_contra! hn
  have hT : (0:ℝ) < T := by exact_mod_cast (Nat.zero_le _).trans_lt hs
  have hb (i : ℕ) (hi : i ∈ range T) : z i = 0 → 2*(T:ℝ) ≤ W i := by
    intro hz
    by_contra! hu
    have h := hrec i (mem_range.mp hi)
    rw [hz, Nat.cast_zero] at h
    have hv := hn i (mem_range.mp hi) hz hu.le
    linarith only [hv,h,mul_le_mul_of_nonneg_left hu.le ht]
  have h := sum_le_sum (s:=range T) (fun i hi =>
    entry_drop ht ht₁.le hT.le (hrec i (mem_range.mp hi)) (hb i hi))
  rw [sum_range_sub (fun i => max (W i - T) 0), max_eq_right (sub_nonpos.mpr hW),
    sub_zero, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
    ← Nat.cast_sum] at h
  have hm : (↑(∑ i ∈ range T, z i):ℝ) < T := by exact_mod_cast hs
  exact (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr ht₁) hT)
    (sub_neg.mpr hm)).not_ge ((le_max_right _ _).trans h)

end WeightBlocks.Deadline
