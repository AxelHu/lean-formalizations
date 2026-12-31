module
public import CommutingLifts.LieVerticesColumnDepth

/-!
# Capacity estimates for columns with bounded row colours
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Adjacent

variable {e : ℕ → ℕ} {k n : ℕ}

def cap (e : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => cap e k n + if e n < k then 1 else 0

theorem cap_sum (e : ℕ → ℕ) (k n : ℕ) : cap e k n =
    ∑ i ∈ range n, if e i < k then 1 else 0 := by
  induction n with
  | zero => simp [cap]
  | succ n ih => rw [cap,ih,sum_range_succ]

abbrev Slots (e : ℕ → ℕ) (k n : ℕ) := {i : Fin n // e i.val < k}

theorem cap_slots (e : ℕ → ℕ) (k n : ℕ) : Fintype.card (Slots e k n) = cap e k n := by
  unfold Slots
  rw [Fintype.card_subtype,Finset.card_filter,cap_sum,← Fin.sum_univ_eq_sum_range]

/-- For a short column keep the original position. In a long one
use the row colour as the new depth. -/
theorem colour {X : Type} [Fintype X] (h : Depth e n)
    (pos : X → ℕ) (bound : ∀ x, pos x < n) (hp : Function.Injective pos)
    (row : X → ℕ) (hi : ∀ x, row x < k)
    (cross : ∀ x y, start e (pos x) = start e (pos y) → row x = row y → x = y) :
    Fintype.card X ≤ cap e k n := by
  let long (s : ℕ) := ∃ j, j < n ∧ start e j = s ∧ k ≤ e j
  have hex (x : X) : ∃ z : Slots e k n,
      start e z.val.val = start e (pos x) ∧
      (long (start e (pos x)) → e z.val.val = row x) ∧
      (¬long (start e (pos x)) → z.val.val = pos x) := by
    by_cases hc : long (start e (pos x))
    · obtain ⟨j,hj,he,hk⟩ := hc
      let i := start e j + row x
      have hl := h.le hj
      have hr := hi x
      have hij : i ≤ j := by unfold i start; omega
      obtain ⟨hs,hd⟩ := h.between hj (show start e j ≤ i from Nat.le_add_right _ _) hij
      have hd' : e i = row x := hd.trans (Nat.add_sub_cancel_left _ _)
      exact ⟨⟨⟨i,hij.trans_lt hj⟩, hd'.trans_lt hr⟩, hs.trans he, fun _ => hd',
        fun hn => False.elim (hn ⟨j,hj,he,hk⟩)⟩
    · have he : e (pos x) < k := lt_of_not_ge (fun hk => hc ⟨_,bound x,rfl,hk⟩)
      exact ⟨⟨⟨_,bound x⟩,he⟩,rfl,fun h => False.elim (hc h),fun _ => rfl⟩
  choose f hf using hex
  rw [← cap_slots]
  apply Fintype.card_le_of_injective f
  intro x y hxy
  have hs := (hf x).1.symm.trans ((congrArg (fun z : Slots e k n => start e z.val.val)
    hxy).trans (hf y).1)
  by_cases hc : long (start e (pos x))
  · apply cross x y hs
    rw [← (hf x).2.1 hc,hxy,(hf y).2.1 (hs ▸ hc)]
  · apply hp
    rw [← (hf x).2.2 hc,hxy,(hf y).2.2 (hs ▸ hc)]

end Adjacent

end LieVertices

end
end CommutingLifts
