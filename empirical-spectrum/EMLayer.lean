import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting layers with a prescribed saving in the prefix and in the tail -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

/-- The exact coefficient in the one-step estimate. -/
theorem step_bound {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (m : ℕ) :
    x^(m+1) + ((m:ℝ)+1) * w * x^m ≤ (x+w)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := mul_le_mul_of_nonneg_right ih hx
    have h' := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx (show x ≤ x+w by linarith) (m+1)) hw
    rw [pow_succ (x+w) (m+1), pow_succ x (m+1)]
    push_cast
    rw [pow_succ x m] at h h' ⊢
    linarith

/-- Number of active groups strictly later than i. -/
def later (s : Finset ℕ) (i : ℕ) := (s.filter (i < ·)).card

/-- Sharp truncated sum for a list of groups in arbitrary order. -/
theorem layers (s : Finset ℕ) (C : ℕ → ℝ) {w y : ℝ} (hw : 0 ≤ w) (hy : 0 ≤ y)
    (h : ∀ i ∈ s, 0 ≤ C i ∧ C i + w * later s i ≤ y) (m : ℕ) :
    ((m:ℝ)+1) * w * (∑ i ∈ s, C i ^ m) +
        (max 0 (y + w - w * s.card)) ^ (m+1) ≤ (y+w) ^ (m+1) := by
  induction s using Finset.induction_on_min with
  | empty => simp [max_eq_right (add_nonneg hy hw)]
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    have hc := h a (mem_insert_self a s)
    have he : later (insert a s) a = s.card := by
      unfold later
      rw [filter_insert, if_neg (lt_irrefl a), filter_true_of_mem ha]
    rw [he] at hc
    obtain ⟨hca,hcb⟩ := hc
    have hz : 0 ≤ y - w * s.card := by linarith
    have recBound := ih (by
      intro i hi
      have r := h i (mem_insert_of_mem hi)
      simpa only [later, filter_insert, if_neg (not_lt.mpr (ha i hi).le)] using r)
    have hstep := step_bound hz hw m
    have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hca (show C a ≤ y - w * s.card by linarith) m)
      (show 0 ≤ ((m:ℝ)+1)*w by positivity)
    rw [sum_insert hn, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one,
      show y+w-w*((s.card:ℝ)+1) = y - w*s.card by ring, max_eq_right hz]
    rw [show y + w - w * (s.card:ℝ) = y - w*s.card + w by ring,
        max_eq_right (add_nonneg hz hw)] at recBound
    linarith

/-- A chosen group pays for the entire power sum. -/
theorem split_exists (s : Finset ℕ) (hs : s.Nonempty) (C : ℕ → ℝ) {w : ℝ}
    (hw : 0 ≤ w) (hC : ∀ i ∈ s, 0 ≤ C i) (m : ℕ) :
    ∃ i ∈ s, let y := C i + w * later s i
             ((m:ℝ)+1) * w * (∑ j ∈ s, C j ^ m) +
                (max 0 (y+w-w*s.card)) ^ (m+1) ≤ (y+w) ^ (m+1) := by
  obtain ⟨i,hi,hm⟩ := exists_max_image s (fun j => C j + w * later s j) hs
  exact ⟨i,hi,layers s C hw (add_nonneg (hC i hi) (by positivity))
    (fun j hj => ⟨hC j hj, hm j hj⟩) m⟩

end Empirical
