import RenewalEquation
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Series

variable {R : Type*} [CommRing R]

def change (B : ℕ → R) : ℕ → R
  | 0 => B 0
  | n+1 => B (n+1) - B n

/-- a 0 is the coefficient of a piece of length one. -/
def deficit (a : ℕ → R) (k : ℕ) := ∑ i ∈ range (k+1), a i - 1

def force (a B : ℕ → R) (n : ℕ) :=
  B (n+1) - ∑ i ∈ range (n+1), a i * B (n-i)

variable (a B : ℕ → R)

theorem telescoping (n : ℕ) :
    ∑ k ∈ range (n+1), change B k = B n := by
  induction n with
  | zero => simp [change]
  | succ n ih => rw [sum_range_succ, ih, change, add_sub_cancel]

theorem backwards (i n : ℕ) (hi : i ≤ n) :
    ∑ k ∈ Ico i (n+1), change B (n-k) = B (n-i) := by
  rw [sum_Ico_eq_sum_range, show n+1-i=n-i+1 by omega]
  refine Eq.trans ?_ (telescoping B (n-i))
  conv_rhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro k _
  rw [show n-(i+k)=n-i+1-1-k by omega]

theorem cumulative (n : ℕ) :
    (∑ k ∈ range (n+1), (∑ i ∈ range (k+1), a i) * change B (n-k)) =
      ∑ i ∈ range (n+1), a i * B (n-i) := by
  simp only [sum_mul]
  have equiv (k i : ℕ) :
      k ∈ range (n+1) ∧ i ∈ range (k+1) ↔ k ∈ Ico i (n+1) ∧ i ∈ range (n+1) := by
    simp only [mem_range, mem_Ico]
    omega
  rw [sum_comm' equiv]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [← mul_sum, backwards B i n (by omega)]

/-- Summation by parts turns the renewal relation into an equation
    driven by the partial sums of the normalized coefficients. -/
theorem difference (n : ℕ) :
    change B (n+1) = force a B n +
      ∑ k ∈ range (n+1), deficit a k * change B (n-k) := by
  have rev := sum_range_reflect (change B) (n+1)
  rw [Nat.add_sub_cancel, telescoping] at rev
  rw [change]
  simp only [force, deficit, sub_mul, one_mul, sum_sub_distrib, cumulative, rev]
  ring

end Series

end FlagRecovery.Pressure
