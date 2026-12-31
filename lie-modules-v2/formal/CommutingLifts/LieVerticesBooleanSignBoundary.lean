module

public import CommutingLifts.LieVerticesBooleanSignSwap

/-!
# Exactly two maximal fillings and their common incidence sign
-/

@[expose] public section

namespace CommutingLifts.LieVertices.BooleanSign
noncomputable section

open Finset Module Differential FlagAction MulAction Equiv Flags
open scoped Classical Flags.Symmetry Flags.Boolean

variable {X : Type} [Fintype X] [DecidableEq X] {x z : Full (Set X)} {a b : X}

namespace Initial
variable (u : Initial x a b) (hx : x.val.card = (⊤ : Set X).ncard + 1)

include hx in
/-- Any filling must restore rank one. Its point lies in the retained pair. -/
theorem fillings (hz : Adds u.face.val z.val) : z = x ∨ z = swap a b • x := by
  have h : Adds u.face.val x.val := ⟨_,u.fill_first⟩
  have hz' : z.val.card = (⊤ : Set X).ncard + 1 := hz.card.trans (h.card.symm.trans hx)
  have h₁ : 1 ≤ (⊤ : Set X).ncard := by
    rw [← Set.ncard_singleton a]
    exact Flags.Boolean.strict.monotone le_top
  obtain ⟨A,hA,rA⟩ := Ranked.hit Flags.Boolean.strict hz' 1 h₁
  obtain ⟨c,rfl⟩ := Set.ncard_eq_one.mp rA
  rcases point_in_pair (x := z) u.ne hA (hz.sub u.pair) with rfl|rfl
  · exact Or.inl (Subtype.ext ((hz.named u.fill_first.1 hA).symm.trans u.fill_first.2))
  · exact Or.inr (Subtype.ext ((hz.named u.fill_second.1 hA).symm.trans u.fill_second.2))

variable (K : Type) [Field K]

omit [DecidableEq X] in
theorem coefficient {c : X} (h : Inserted ({c} : Set X) u.face z) :
    incidence K z.val u.face.val = -1 := by
  rw [incidence_at K h.1 h.2,
    Ranked.bottom_step (x := u.face) Flags.Boolean.strict (Set.ncard_empty X)
      (Set.ncard_singleton c),pow_one]

include hx in
/-- On the full relative cochain complex the two top indicators sum to
the coboundary of minus the indicator of their common rank-one deletion. -/
theorem boundary :
    Cut.d K ⊥ ⊤ (Pi.single u.face (-1)) =
      Pi.single x 1 + Pi.single (swap a b • x) 1 := by
  funext z
  rw [Cut.apply_d,Finset.sum_eq_single u.face]
  · rw [Pi.single_eq_same,Pi.add_apply]
    by_cases h : Adds u.face.val z.val
    · rcases u.fillings hx h with rfl|rfl
      · rw [u.coefficient K u.fill_first,Pi.single_eq_same,Pi.single_eq_of_ne u.distinct]
        simp
      · rw [u.coefficient K u.fill_second,Pi.single_eq_same,Pi.single_eq_of_ne u.distinct.symm]
        simp
    have ne : z ≠ x := fun e => h (e.symm ▸ (show Adds u.face.val x.val from ⟨_,u.fill_first⟩))
    have ne' : z ≠ swap a b • x := fun e =>
      h (e.symm ▸ (show Adds u.face.val (swap a b • x).val from ⟨_,u.fill_second⟩))
    rw [Pi.single_eq_of_ne ne,Pi.single_eq_of_ne ne',incidence,dite_eq_right h,zero_mul,zero_add]
  · intro y _ ne
    rw [Pi.single_eq_of_ne ne,mul_zero]
  · simp

end Initial

end
end CommutingLifts.LieVertices.BooleanSign
