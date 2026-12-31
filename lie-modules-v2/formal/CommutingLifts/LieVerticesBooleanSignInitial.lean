module

public import CommutingLifts.LieVerticesBooleanFlags
public import CommutingLifts.LieVerticesTopClasses

/-!
# The first two levels of a maximal Boolean flag
-/

@[expose] public section

namespace CommutingLifts.LieVertices.BooleanSign
noncomputable section

open Finset Module Differential FlagAction MulAction Equiv Flags
open scoped Classical Flags.Symmetry Flags.Boolean

variable {X : Type} {x : Full (Set X)} {a b : X}

/-- The successive insertions of a and b at the bottom of a flag. -/
structure Initial (x : Full (Set X)) (a b : X) : Prop where
  ne : a ≠ b
  first : ({a} : Set X) ∈ x.val
  second : ({a,b} : Set X) ∈ x.val

theorem point_in_pair {c : X} (hne : a ≠ b)
    (h₁ : ({c} : Set X) ∈ x.val) (h₂ : ({a,b} : Set X) ∈ x.val) :
    c = a ∨ c = b := by
  rcases x.property.total _ h₁ _ h₂ with h|h
  · simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using
      (show c ∈ ({a,b} : Set X) from h (Set.mem_singleton c))
  · have e : a = c := Set.mem_singleton_iff.mp (h (by simp))
    have e' : b = c := Set.mem_singleton_iff.mp (h (by simp))
    exact (hne (e.trans e'.symm)).elim

theorem exists_initial [Fintype X] (h : 2 ≤ (⊤ : Set X).ncard)
    (hx : x.val.card = (⊤ : Set X).ncard + 1) : ∃ a b : X, Initial x a b := by
  obtain ⟨A,hA,rA⟩ := Ranked.hit Flags.Boolean.strict hx 1 (by omega)
  obtain ⟨B,hB,rB⟩ := Ranked.hit Flags.Boolean.strict hx 2 h
  obtain ⟨c,rfl⟩ := Set.ncard_eq_one.mp rA
  obtain ⟨a,b,ne,rfl⟩ := Set.ncard_eq_two.mp rB
  rcases point_in_pair (x := x) ne hA hB with rfl|rfl
  · exact ⟨_,_,ne,hA,hB⟩
  · exact ⟨_,_,ne.symm,hA,by rwa [Set.pair_comm]⟩

namespace Initial

variable (u : Initial x a b)

/-- Delete rank one, retaining the two distinguished endpoints. -/
def face (u : Initial x a b) : Full (Set X) := by
  have lo : (⊥ : Set X) ≠ {a} := by simp
  have hi : (⊤ : Set X) ≠ {a} := by
    intro he
    have h : b ∈ ({a} : Set X) := he ▸ (show b ∈ (⊤ : Set X) from trivial)
    exact u.ne (Set.mem_singleton_iff.mp h).symm
  exact ⟨x.val.erase {a},mem_erase.mpr ⟨lo,x.property.first⟩,
    mem_erase.mpr ⟨hi,x.property.last⟩,fun _ _ => ⟨bot_le,le_top⟩,
    fun i h j k => x.property.total i (mem_erase.mp h).2 j (mem_erase.mp k).2⟩

theorem fill_first : Inserted ({a} : Set X) u.face x :=
  ⟨notMem_erase _ _,insert_erase u.first⟩

theorem pair : ({a,b} : Set X) ∈ u.face.val := by
  refine mem_erase.mpr ⟨?_,u.second⟩
  intro e
  exact u.ne (Set.mem_singleton_iff.mp
    (e ▸ (show b ∈ ({a,b} : Set X) by simp))).symm

end Initial

end
end CommutingLifts.LieVertices.BooleanSign
