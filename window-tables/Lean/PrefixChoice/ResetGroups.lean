module
public import PrefixChoice.ForbiddenLadder

/-!
# One step of the ordered reset construction
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

variable {Y Z : Type}

/-- At level j, the earlier child groups have already split, while rows in
deeper groups must be counted by *old* identity. -/
def Reset (D : Finset Y) (level : Y → ℕ) (parent : Y → Z) (m : ℕ) :=
  ∀ j : ℕ, #(D.filter fun y => level y = j) +
    #((D.filter fun y => j < level y).image parent) ≤ m

theorem Reset.count {D : Finset Y} {level : Y → ℕ} {parent : Y → Z}
    {m : ℕ} (hr : Reset D level parent m)
    (h : ∀ w ∈ D, ∀ x ∈ D, level w < level x →
      ∀ y ∈ D, parent x = parent y → x = y) :
    #D ≤ m := by
  by_cases hn : D.Nonempty
  · have he : ∃ j : ℕ, ∃ w ∈ D, level w = j := by
      obtain ⟨w,hw⟩ := hn
      exact ⟨level w,w,hw,rfl⟩
    let j := Nat.find he
    obtain ⟨w,hw,hj⟩ := Nat.find_spec he
    have hm (x) (hx : x ∈ D) : j ≤ level x := Nat.find_min' he ⟨x,hx,rfl⟩
    have hi : Set.InjOn parent ↑(D.filter fun y => j < level y) := by
      intro x hx y hy hp
      obtain ⟨hx',hl⟩ := mem_filter.mp hx
      exact h w hw x hx' (hj.symm ▸ hl) y (mem_filter.mp hy).1 hp
    have ha := hr j
    rw [card_image_iff.mpr hi] at ha
    have hf : D.filter (fun y => level y = j) = D.filter (fun y => ¬ j < level y) := by
      refine filter_congr fun y hy => ?_
      have := hm y hy
      omega
    rw [hf,Nat.add_comm,card_filter_add_card_filter_not] at ha
    exact ha
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- The current pair uses a. An older pair in shell j uses b(j).
All singleton labels further out occur in the earlier reservoir. -/
theorem Reset.five {D : Finset Y} {level : Y → ℕ} {parent : Y → Z}
    {a : Finset α} {B E : ℕ → Finset α} {f : Y → α}
    (hr : Reset D level parent 3)
    (ho : ∀ w ∈ D, ∀ i, level w < i → f w ∈ E i)
    (ht : ∀ x ∈ D, ∀ y ∈ D, parent x = parent y → x ≠ y →
      B (level x) ⊆ D.image f)
    (hb : ∀ i, 0 < i → ∀ e ∈ E i, ¬Visible H (insert e (a ∪ B i)))
    (hv : Visible H (a ∪ D.image f)) : 2 + #D ≤ 5 := by
  suffices #D ≤ 3 by omega
  apply hr.count
  intro w hw x hx hlt y hy hp
  by_contra hne
  apply hb _ (Nat.zero_lt_of_lt hlt) _ (ho w hw _ hlt)
  refine hv.mono (insert_subset (mem_union_right _ (mem_image_of_mem _ hw)) ?_)
  exact union_subset subset_union_left ((ht x hx y hy hp hne).trans subset_union_right)

end PrefixChoice.Window
