import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.ByContra

noncomputable section
namespace FlagRecovery.Smooth

/-! The integer locations of the possible obstruction.
Use one-based columns, so a missing pivot followed by a pivot is
rank (i-1) = rank i and rank (i+1) = rank i + 1. -/

namespace Positions
variable {rank : ℕ → ℕ} {d k r i : ℕ}

def Relevant (d k r i : ℕ) : Prop :=
  1 + (k-r) ≤ i ∧ i + 1 + (r-k) ≤ d

theorem span (h : ∀ j < d, rank j ≤ rank (j+1) ∧ rank (j+1) ≤ rank j + 1)
    {i k : ℕ} (hi : i ≤ k) (hk : k ≤ d) :
    rank i ≤ rank k ∧ rank k ≤ rank i + (k-i) := by
  induction k, hi using Nat.le_induction with
  | base => simp
  | succ k hk' ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨c,e⟩ := h k (by omega)
    omega

theorem consecutive (h : ∀ j < d, rank j ≤ rank (j+1) ∧ rank (j+1) ≤ rank j + 1)
    (hk : k ≤ d) (hr : rank d = r) (hl : rank 0 = 0) (hbad : rank k < min k r) :
    ∃ i, Relevant d k r i ∧ rank (i-1) = rank i ∧ rank (i+1) = rank i + 1 := by
  have hkr := span h hk (le_refl _)
  have hr' := span h (Nat.zero_le d) (le_refl _)
  let L := k-r
  let U := d-(r-k)
  have h₁ : ∃ j, L ≤ j ∧ j < k ∧ rank j = rank (j+1) := by
    by_contra! H
    have H' (n : ℕ) (hn : L ≤ n) (hn' : n ≤ k) : n - L ≤ rank n := by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n h₀ ih =>
        have h₂ := H n h₀ hn'
        have h₃ := h n (by omega)
        have h₄ := ih (by omega)
        omega
    have H₀ := H' k (by unfold L; omega) (le_refl _)
    unfold L at H₀
    omega
  obtain ⟨j,hj,hj',hj₀⟩ := h₁
  have h₂ : rank k < rank U := by
    have h₃ := span h (show U ≤ d by unfold U; omega) (le_refl _)
    unfold U at *
    omega
  have h₃ := span h (show j+1 ≤ k by omega) hk
  have h₄ : ∃ n, j+1 ≤ n ∧ rank j < rank n := ⟨U, by unfold U; omega, by omega⟩
  let n := Nat.find h₄
  obtain ⟨hn,hn'⟩ := (show j+1 ≤ n ∧ rank j < rank n from Nat.find_spec h₄)
  have hu : n ≤ U := Nat.find_min' h₄ ⟨by unfold U; omega, by omega⟩
  have h₅ : j+2 ≤ n := by
    by_contra! H
    have : n = j+1 := by omega
    rw [this] at hn'
    omega
  have h₆ : rank (n-1) ≤ rank j := by
    by_contra! H
    exact Nat.find_min h₄ (show n-1 < n by omega) ⟨by omega,H⟩
  have hd : n ≤ d := by unfold U at hu; omega
  have h₇ := span h (show j ≤ n-1-1 by omega) (by omega)
  have h₈ := span h (show n-1-1 ≤ n-1 by omega) (by omega)
  have h₉ := span h (show n-1 ≤ n by omega) hd
  refine ⟨n-1,?_,by omega,?_⟩
  · unfold Relevant
    unfold L at hj
    unfold U at hu
    omega
  · rw [Nat.sub_add_cancel (by omega)]
    omega

theorem sharp_index (hk : 1 ≤ k) (hd : k < d) (hr : 1 ≤ r) (hrd : r < d)
    (h : Relevant d k r i) :
    min i k - (r+i-d) > k-r := by
  unfold Relevant at h
  omega

theorem first_pivots (h : ∀ j < d, rank j ≤ rank (j+1) ∧ rank (j+1) ≤ rank j + 1)
    (hl : rank 0 = 0) (hgood : ∀ i, 0 < i → i < d →
      rank (i-1) = rank i → rank (i+1) ≠ rank i + 1) (hk : k ≤ d) :
    rank k = min k (rank d) := by
  have h₀ := span h (Nat.zero_le k) hk
  have h₁ := span h hk (le_refl _)
  by_contra hn
  obtain ⟨i,hi,hi₀,hi₁⟩ := consecutive h hk rfl hl (by omega)
  unfold Relevant at hi
  exact hgood i (by omega) (by omega) hi₀ hi₁

end Positions
end FlagRecovery.Smooth
