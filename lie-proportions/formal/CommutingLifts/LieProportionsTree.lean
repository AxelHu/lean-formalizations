module
public import CommutingLifts.LieProportionsLex

/-!
# Lyndon bracketings with separate choices in repeated degree slots
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Necklaces

inductive Tree (α : Type)
  | leaf : α → Tree α
  | node : Tree α → Tree α → Tree α

namespace Tree

variable {α : Type} {n : ℕ}

def word : Tree α → List α
  | leaf i => [i]
  | node u v => u.word ++ v.word

def Good [LinearOrder α] : Tree α → Prop
  | leaf _ => True
  | node u v => Good u ∧ Good v ∧ u.word ++ v.word < v.word ++ u.word

theorem bracket [LinearOrder α] (x : List α) (hp : 0 < x.length) (h : SuffixMin x) :
    ∃ t : Tree α, t.Good ∧ t.word = x := by
  by_cases hl : 1 < x.length
  · obtain ⟨u,v,he,hu,hv,h1,h2⟩ := split_suffix h hl
    obtain ⟨s,hs,hs'⟩ := bracket u hu h1
    obtain ⟨t,ht,ht'⟩ := bracket v hv h2
    refine ⟨node s t, ⟨hs,ht,?_⟩, ?_⟩
    · rw [hs',ht',← he]
      exact suffix_rot h u v he hu hv
    · rw [word,hs',ht',he]
  · match x with
    | [] => contradiction
    | [i] => exact ⟨leaf i,trivial,rfl⟩
    | i :: j :: r => simp at hl
termination_by x.length
decreasing_by all_goals rw [he, List.length_append]; omega

theorem tree_exists (c : Neck n) :
    ∃ t : Tree (Fin n), t.Good ∧ t.word = Series.string c.val.val :=
  bracket _ (by rw [string_length]; omega) (suffix_of_canon c.val)

def canonical (c : Neck n) := Classical.choose (tree_exists c)

theorem good (c : Neck n) : (canonical c).Good := (Classical.choose_spec (tree_exists c)).1

theorem word_canon (c : Neck n) : (canonical c).word = Series.string c.val.val :=
  (Classical.choose_spec (tree_exists c)).2

theorem distinct : Function.Injective (fun c : Neck n => (canonical c).word) := by
  intro c d h
  simp only [word_canon] at h
  exact Subtype.ext (Subtype.ext (Series.string_injective h))

def Assign (B : α → Type) : Tree α → Type
  | leaf i => B i
  | node s t => Assign B s × Assign B t

variable {B : α → Type}

def spell (t : Tree α) : Assign B t → List (Σ i, B i) :=
  match t with
  | leaf i => fun j => [⟨i,j⟩]
  | node s t => fun p => spell s p.1 ++ spell t p.2

theorem spell_word (t : Tree α) (x : Assign B t) : (spell t x).map Sigma.fst = t.word := by
  induction t with
  | leaf i => rfl
  | node s t hs ht => rw [spell, List.map_append, hs, ht, word]

theorem spell_len (t : Tree α) (x : Assign B t) : (spell t x).length = t.word.length := by
  rw [← List.length_map (f := Sigma.fst), spell_word]

theorem spell_injective (t : Tree α) : Function.Injective (spell (B := B) t) := by
  induction t with
  | leaf i =>
    intro x y h
    exact Sigma.mk.inj_iff.mp (List.cons.inj h).1 |>.2 |> eq_of_heq
  | node s t hs ht =>
    intro x y h
    change spell s x.1 ++ spell t x.2 = spell s y.1 ++ spell t y.2 at h
    obtain ⟨h₁,h₂⟩ := List.append_inj h ((spell_len _ _).trans (spell_len _ _).symm)
    exact Prod.ext (hs h₁) (ht h₂)

@[instance_reducible] def chooseFinite (B : α → Type) [∀ i, Fintype (B i)] :
    (t : Tree α) → Fintype (Assign B t)
  | leaf i => inferInstanceAs (Fintype (B i))
  | node s t =>
    letI := chooseFinite B s
    letI := chooseFinite B t
    inferInstanceAs (Fintype (Assign B s × Assign B t))

attribute [instance] chooseFinite

theorem card_slots (B : α → Type) [∀ i, Fintype (B i)] (t : Tree α) :
    Fintype.card (Assign B t) = (t.word.map (fun i => Fintype.card (B i))).prod := by
  induction t with
  | leaf i =>
    change Fintype.card (B i) = _
    simp [word]
  | node s t hs ht =>
    change Fintype.card (Assign B s × Assign B t) = _
    rw [Fintype.card_prod, word, List.map_append, List.prod_append, hs, ht]

end Tree

end Necklaces

end LieProportions

end
end CommutingLifts
