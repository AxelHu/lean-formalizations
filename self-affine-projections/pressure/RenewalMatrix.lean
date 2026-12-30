import RenewalEquation
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan

variable {R : Type*} [CommRing R]

variable (w : ℕ → ℕ → R) (N : ℕ)

/-- Entries indexed by the endpoints of a half-open interval. -/
def whole (i j : ℕ) : R :=
  if i ≤ j then product w i (j - i) else 0

def part (i j : ℕ) : R :=
  if i < j then piece w N i (j - i - 1) else 0

theorem convolution (i j : ℕ) (hj : j ≤ N) :
    ∑ k ∈ range (N + 1), whole w i k * part w N k j =
      whole w i j - if i = j then 1 else 0 := by
  rw [← sum_subset (s₁ := Ico i j) (by
    intro k hk
    rw [mem_Ico] at hk
    rw [mem_range]
    omega) (by
    intro k _ hk
    simp only [mem_Ico] at hk
    by_cases h : i ≤ k
    · simp [part, show ¬ k < j by omega]
    · simp [whole, h])]
  rw [sum_Ico_eq_sum_range]
  by_cases h : i < j
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show j - i ≠ 0 by omega)
    rw [if_neg (show i ≠ j by omega), sub_zero, hn]
    conv_rhs => rw [whole, if_pos (le_of_lt h), hn, from_right w N i n (by omega)]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    rw [whole, part, if_pos (by omega), if_pos (by omega),
      show i + k - i = k by omega, show j - (i + k) - 1 = n - k by omega]
  rw [Nat.sub_eq_zero_of_le (by omega : j ≤ i), sum_range_zero]
  by_cases he : i = j
  · subst j
    simp [whole, product]
  simp [whole, he, show ¬ i ≤ j by omega]

abbrev Mat (R : Type*) (N : ℕ) := Matrix (Fin (N + 1)) (Fin (N + 1)) R

def W : Mat R N := Matrix.of fun i j => whole w i j

def A : Mat R N := Matrix.of fun i j => part w N i j

theorem right_mul : W w N * A w N = W w N - 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
  change (∑ k : Fin (N + 1), whole w i k.val * part w N k.val j) =
      whole w i j - if i = j then 1 else 0
  rw [Fin.sum_univ_eq_sum_range (fun k => whole w i k * part w N k j),
      convolution w N _ _ (by omega)]
  simp [Fin.ext_iff]

theorem inverse : W w N * (1 - A w N) = 1 := by
  rw [mul_sub, mul_one, right_mul, sub_sub_cancel]

theorem left_mul : A w N * W w N = W w N - 1 := by
  have h := mul_eq_one_comm.mp (inverse w N)
  rw [sub_mul, one_mul] at h
  rw [← h]
  rw [sub_sub_cancel]

end Scan

end FlagRecovery.Pressure
