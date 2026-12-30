import WindowExpansion
import WindowCoverage

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan

variable {R : Type*} [CommRing R]

open Classical
variable {N n : ℕ}

/-- A single connected piece, with the unmarked singleton removed. -/
def active (w : ℕ → ℕ → R) (l : ℕ) (q : Paths N n) :=
  if 0 < digit q 0 then segment w l q else 0

theorem inactive_sum (w : ℕ → ℕ → R) (l : ℕ) (hw : w l 0 = 1) :
    ∑ q : Paths N (n+1), (segment w l q - active w l q) = if n = 0 then 1 else 0 := by
  rw [push_sum, sum_eq_single_of_mem (0 : Fin (N+1)) (mem_univ _)]
  · simp only [active, push_head, Fin.val_zero, lt_self_iff_false, if_false,
        sub_zero, segment_push, step, Nat.zero_sub, ← mul_sum, held_sum]
    cases n with
    | zero => simp [run, hw]
    | succ n => simp [run]
  intro d _ hd
  have hp : 0 < d.val := Nat.pos_of_ne_zero fun h => hd (Fin.ext h)
  simp [active, hp]

theorem active_sum (w : ℕ → ℕ → R) (l : ℕ) (hw : w l 0 = 1) :
    ∑ q : Paths N (n+1), active w l q = piece w N l n - if n = 0 then 1 else 0 := by
  have h := inactive_sum (N := N) (n := n) w l hw
  rw [sum_sub_distrib, segment_sum] at h
  rw [← h, sub_sub_cancel]

theorem full_marks (q : Paths N n) (hd : 0 < digit q 0)
    (h : ∀ i < n, 0 < i → 0 < depth q 0 i) (ht : depth q 0 n = 0) :
    ∑ i ∈ range n, digit q i = n := by
  have all : range n ⊆ marks q n := by
    intro i hi
    rw [mem_range] at hi
    apply window_marked q hi
    rw [window, mem_Ico, width]
    by_cases hz : i = 0
    · subst i
      omega
    have := h i hi (by omega)
    omega
  rw [← total_marks, Subset.antisymm (within q ht) all, card_range]

theorem active_rule (w : ℕ → ℕ → R) (l : ℕ) (q : Paths N n) :
    active w l q ≠ 0 →
    0 < digit q 0 ∧ (∑ i ∈ range n, digit q i) = n ∧ active w l q = leaf w l 0 q := by
  unfold active segment
  split
  · rename_i hd
    split
    · rename_i hh
      intro h
      have ht : depth q 0 n = 0 := by
        by_contra he
        exact h (if_neg he)
      exact ⟨hd, full_marks q hd hh ht, rfl⟩
    simp
  simp

end Scan

end FlagRecovery.Pressure
