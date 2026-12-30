import RenewalScan

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan

variable {R : Type*} [CommRing R]

variable (w : ℕ → ℕ → R) (N l : ℕ)

theorem resume_spill (n b : ℕ) (h : n < b) :
    resume w N l n b = 0 := by
  unfold resume
  apply sum_eq_zero
  intro k _
  rw [spill w N _ _ b (by omega), zero_mul]

theorem next_step (n b : ℕ) (hn : n + 1 ≤ N) (hb : b ≤ n + 1)
    (ih : ∀ a ≤ n, resume w N l n a = product w l n) :
    ∑ d ∈ range (N + 1), step w (l + n) b d * resume w N l n (b + d - 1) =
      product w l (n + 1) := by
  let m := n + 1 - b
  have bound : m + 1 ≤ N + 1 := by omega
  rw [← sum_subset (range_mono bound) (by
    intro d _ hd
    rw [mem_range] at hd
    rw [resume_spill w N l n _ (by omega), mul_zero])]
  rw [product, show w (l + n) (n + 1) = ∑ d ∈ range (m + 1), step w (l + n) b d by
    rw [step_sum, show b + m = n + 1 by omega], sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [mem_range] at hd
  rw [ih _ (by omega)]

theorem resume_eq (n : ℕ) (hn : n ≤ N) :
    ∀ b ≤ n, resume w N l n b = product w l n := by
  induction n with
  | zero =>
    intro b hb
    exact (Nat.eq_zero_of_le_zero hb).symm ▸ restart w N l 0
  | succ n ih =>
    intro b hb
    by_cases h : b = 0
    · rw [h, restart]
    rw [extend w N l _ _ h]
    exact next_step w N l n b hn hb (ih (by omega))

/-- The factor on the right is the completed run, without using windows
belonging to a preceding piece. We do not assume a renewal identity. -/
theorem from_right (n : ℕ) (hn : n + 1 ≤ N) :
    product w l (n + 1) =
      ∑ k ∈ range (n + 1), product w l k * piece w N (l + k) (n - k) := by
  rw [← next_step w N l n 0 hn (by omega) (resume_eq w N l n (by omega))]
  simp only [Nat.zero_add, resume, piece, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [show l + k + (n - k) = l + n by omega]
  apply sum_congr rfl
  intro d _
  ring

end Scan

end FlagRecovery.Pressure
