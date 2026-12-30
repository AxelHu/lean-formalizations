import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan

/- Positions start at zero. The second argument of a window is its length.
   No hypothesis is made on windows longer than the available string. -/
variable {R : Type*} [CommRing R]

def step (w : ℕ → ℕ → R) (pos b : ℕ) : ℕ → R
  | 0 => w pos b
  | d + 1 => w pos (b + d + 1) - w pos (b + d)

def product (w : ℕ → ℕ → R) (l : ℕ) : ℕ → R
  | 0 => 1
  | n + 1 => w (l + n) (n + 1) * product w l n

/-- From the rightmost position, finish exactly the next n letters.
b is the number of positions already marked, including the current one.
With an empty mark the scan must stop. N bounds each choice of new letters. -/
def run (w : ℕ → ℕ → R) (N l : ℕ) : ℕ → ℕ → R
  | 0, b => if b = 0 then 1 else 0
  | n + 1, b =>
    if b = 0 then 0
    else ∑ d ∈ range (N + 1), step w (l + n) b d * run w N l n (b + d - 1)

/-- A new piece may also be started by the empty mark. Its length is n+1. -/
def piece (w : ℕ → ℕ → R) (N l n : ℕ) : R :=
  ∑ d ∈ range (N + 1), step w (l + n) 0 d * run w N l n (d - 1)

variable (w : ℕ → ℕ → R) (N l : ℕ)

theorem step_sum (i b m : ℕ) :
    ∑ d ∈ range (m + 1), step w i b d = w i (b + m) := by
  rw [sum_range_succ']
  have h := sum_range_sub (fun a => w i (b + a)) m
  simp only [Nat.add_zero, ← Nat.add_assoc] at h
  simp only [step, h, sub_add_cancel]

theorem spill (n b : ℕ) (h : n < b) : run w N l n b = 0 := by
  induction n generalizing b with
  | zero => simp [run, show b ≠ 0 by omega]
  | succ n ih =>
    rw [run, if_neg (by omega)]
    apply sum_eq_zero
    intro d _
    rw [ih (b + d - 1) (by omega), mul_zero]

/-- Sum over the possible first positions of a piece continuing a mark.
The prefix before that position has no remaining constraint. -/
def resume (n b : ℕ) : R :=
  ∑ k ∈ range (n + 1), run w N (l + k) (n - k) b * product w l k

theorem restart (n : ℕ) : resume w N l n 0 = product w l n := by
  unfold resume
  rw [sum_eq_single_of_mem n (by simp)]
  · simp [run]
  intro k hk hne
  rw [mem_range] at hk
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (show n - k ≠ 0 by omega)
  rw [ha, run, if_pos rfl, zero_mul]

theorem extend (n b : ℕ) (hb : b ≠ 0) :
    resume w N l (n + 1) b =
      ∑ d ∈ range (N + 1), step w (l + n) b d * resume w N l n (b + d - 1) := by
  unfold resume
  rw [sum_range_succ, Nat.sub_self, run, if_neg hb, zero_mul, add_zero]
  simp only [mul_sum]
  rw [Finset.sum_comm (s := range (N + 1))]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [show n + 1 - k = n - k + 1 by omega, run, if_neg hb,
      show l + k + (n - k) = l + n by omega, sum_mul]
  apply sum_congr rfl
  intro d _
  rw [mul_assoc]

end Scan

end FlagRecovery.Pressure
