module
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Algebra.Ring.Basic

/-!
# Integral tests on two-row polytabloids for the Dynkin element
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open scoped Classical

namespace Dynkin

/-- Inverse of the cycle (1 ... j), extended by the identity. -/
def turn (j i : ℕ) : ℕ :=
  if i = 1 then j else if 1 < i ∧ i ≤ j then i - 1 else i

def hit (a b i j : ℕ) : ℤ :=
  if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

/-- The test polytabloid has column pairs (1,4) and (5,3). -/
def test (i j : ℕ) : ℤ :=
  hit 1 5 i j - hit 1 3 i j - hit 4 5 i j + hit 4 3 i j

/-- The j-th word has j factors, acting in degree j+1. -/
def pair : ℕ → ℕ → ℕ → ℤ
  | 0, i, j => test i j
  | n+1, i, j => pair n i j - pair n (turn (n+2) i) (turn (n+2) j)

theorem pair_symm (n i j : ℕ) : pair n i j = pair n j i := by
  induction n generalizing i j with
  | zero =>
    have h (a b) : hit a b i j = hit a b j i := by
      simp only [hit, and_comm, or_comm]
    unfold pair test
    rw [h, h, h, h]
  | succ n ih => rw [pair, pair, ih i j, ih (turn (n+2) i)]

theorem outside (n i j : ℕ) (h5 : 5 < j) (hn : n+1 < j) : pair n i j = 0 := by
  induction n generalizing i with
  | zero =>
    have h1 : j ≠ 1 := by omega
    have h3 : j ≠ 3 := by omega
    have h4 : j ≠ 4 := by omega
    have h5' : j ≠ 5 := by omega
    simp [pair, test, hit, h1, h3, h4, h5']
  | succ n ih =>
    have hj : turn (n+2) j = j := by
      simp [turn, show j ≠ 1 by omega, show ¬ j ≤ n + 2 by omega]
    rw [pair, hj, ih i (by omega), ih _ (by omega), sub_zero]

theorem step_one (n j : ℕ) (h : 4 ≤ n) : pair (n+1) 1 j = pair n 1 j := by
  rw [pair, pair_symm n (turn (n+2) 1), show turn (n+2) 1 = n+2 by simp [turn],
    outside n _ (n+2) (by omega) (by omega), sub_zero]

theorem edge_one (n j : ℕ) (h : 4 ≤ n) : pair n 1 j = pair 4 1 j := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [step_one n j hn, ih]

theorem edge_two (n : ℕ) (hn : 4 ≤ n) : pair n 2 3 = -1 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h2 : turn (n+2) 2 = 1 := by simp [turn, show 2 ≤ n + 2 by omega]
    have h3 : turn (n+2) 3 = 2 := by simp [turn, show 3 ≤ n + 2 by omega]
    rw [pair, h2, h3, ih, edge_one n _ hn]
    decide

theorem edge_three (n : ℕ) (hn : 4 ≤ n) : pair n 3 4 = (n : ℤ) - 5 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h3 : turn (n+2) 3 = 2 := by simp [turn, show 3 ≤ n + 2 by omega]
    have h4 : turn (n+2) 4 = 3 := by simp [turn, show 4 ≤ n + 2 by omega]
    rw [pair, h3, h4, ih, edge_two n hn]
    omega

theorem far_two (n j : ℕ) (hn : 4 ≤ n) (hj : 7 ≤ j) : pair n 2 j = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact outside _ _ _ (by omega) (by omega)
  | succ n hn ih =>
    have h2 : turn (n+2) 2 = 1 := by simp [turn, show 2 ≤ n + 2 by omega]
    have hh : 5 < turn (n+2) j := by unfold turn; split_ifs <;> omega
    rw [pair, h2, ih, edge_one n _ hn, outside 4 _ _ hh (by omega), sub_zero]

theorem far_three (n : ℕ) (hn : 4 ≤ n) : pair n 3 8 = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact outside _ _ _ (by decide) (by decide)
  | succ n hn ih =>
    have h3 : turn (n+2) 3 = 2 := by simp [turn, show 3 ≤ n + 2 by omega]
    have hh : 7 ≤ turn (n+2) 8 := by unfold turn; split_ifs <;> omega
    rw [pair, h3, ih, far_two _ _ hn hh, sub_zero]

def rectangle (n b : ℕ) : ℤ := pair n 1 2 - pair n 1 b - pair n 3 2 + pair n 3 b

theorem linear_pair (n : ℕ) (h : 5 ≤ n) : rectangle (n-1) 4 = (n : ℤ) - 2 := by
  have hn : 4 ≤ n-1 := by omega
  rw [rectangle, edge_one _ 2 hn, edge_one _ 4 hn, pair_symm _ 3 2, edge_two _ hn,
    edge_three _ hn, show pair 4 1 2 = 0 by decide, show pair 4 1 4 = -3 by decide]
  omega

theorem unit_pair (n : ℕ) (h : 8 ≤ n) : rectangle (n-1) 8 = 1 := by
  have hn : 4 ≤ n-1 := by omega
  rw [rectangle, edge_one _ 2 hn, edge_one _ 8 hn, pair_symm _ 3 2, edge_two _ hn,
    far_three _ hn]
  decide

end Dynkin

end LieVertices

end
end CommutingLifts
