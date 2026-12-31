module

public import CommutingLifts.LieVerticesBooleanSignInitial
public import Mathlib.GroupTheory.Perm.Sign

/-!
# A transposition fixes the deleted flag pointwise
-/

@[expose] public section

namespace CommutingLifts.LieVertices.BooleanSign
noncomputable section

open Finset Module Differential FlagAction MulAction Equiv Flags
open scoped Classical Flags.Symmetry Flags.Boolean

variable {X : Type} {x : Full (Set X)} {a b : X}

namespace Initial
variable (u : Initial x a b)

/-- In the face either both points have been inserted or neither has. -/
theorem together {A : Set X} (hA : A ∈ u.face.val) : a ∈ A ↔ b ∈ A := by
  have h := u.fill_first.sub hA
  constructor
  · intro ha
    by_contra hb
    have e : A = {a} := by
      apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr ha)
      have l : A ≤ ({a,b} : Set X) :=
        (x.property.total _ h _ u.second).resolve_right (fun l => hb (l (by simp)))
      intro t ht
      rcases Set.mem_insert_iff.mp (l ht) with e|e
      · exact Set.mem_singleton_iff.mpr e
      · exact (hb ((Set.mem_singleton_iff.mp e) ▸ ht)).elim
    exact u.fill_first.1 (e ▸ hA)
  · intro hb
    rcases x.property.total _ h _ u.first with l|l
    · exact (u.ne (Set.mem_singleton_iff.mp (l hb)).symm).elim
    · exact l (Set.mem_singleton a)

variable [DecidableEq X]

theorem fixes : swap a b • u.face = u.face := by
  apply (Symmetry.fixes_flag _ _).mpr
  intro A hA
  ext t
  change (swap a b).symm t ∈ A ↔ t ∈ A
  rw [Equiv.symm_swap]
  by_cases h : t = a
  · subst t
    rw [swap_apply_left]
    exact (u.together hA).symm
  by_cases h' : t = b
  · subst t
    rw [swap_apply_right]
    exact u.together hA
  rw [swap_apply_of_ne_of_ne h h']

theorem fill_second : Inserted ({b} : Set X) u.face (swap a b • x) := by
  let t : Set X ≃o Set X := Symmetry.relabel (swap a b)
  have ht : t {a} = {b} := by
    ext y
    change (swap a b).symm y = a ↔ y = b
    rw [Equiv.symm_apply_eq,swap_apply_left]
  have he : Inserted (t {a}) (swap a b • u.face) (swap a b • x) :=
    Send.inserted t.toOrderEmbedding t.map_bot t.map_top u.fill_first
  rwa [ht,u.fixes] at he

include u in
theorem distinct : x ≠ swap a b • x := by
  intro e
  have h := u.fill_second.mem
  rw [← e] at h
  rcases x.property.total _ u.first _ h with l|l
  · exact u.ne (Set.mem_singleton_iff.mp (l (Set.mem_singleton a)))
  · exact u.ne (Set.mem_singleton_iff.mp (l (Set.mem_singleton b))).symm

end Initial

end
end CommutingLifts.LieVertices.BooleanSign
