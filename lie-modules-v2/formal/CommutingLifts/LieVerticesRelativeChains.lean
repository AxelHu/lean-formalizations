module
public import CommutingLifts.LieVerticesRelativeWordBoundary

/-!
# The reduced chain complex of strictly ordered lists
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

namespace Simplicial

variable {P A R : Type} [AddCommGroup A] [CommRing R] [Module R A]


variable [PartialOrder P] [Fintype P] {F : List P → Prop}

/-- Ordered simplices. Length n corresponds to reduced degree n−1. -/
structure Ordered (F : List P → Prop) : Prop where
  strict : ∀ ⦃a⦄, F a → a.Pairwise (· < ·)
  closed : ∀ ⦃a b⦄, a.Sublist b → F b → F a

omit [Fintype P] in
theorem Ordered.finite [Finite P] (h : Ordered F) :
    {a | F a}.Finite := by
  refine Set.Finite.of_injOn (f := List.toFinset)
    (Set.mapsTo_univ _ _) ?_ Set.finite_univ
  intro a ha b hb he
  apply List.Pairwise.eq_of_mem_iff (h.strict ha) (h.strict hb)
  intro x
  simpa using (show x ∈ a.toFinset ↔ x ∈ b.toFinset from by rw [he])

def chain (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (F : List P → Prop) (n : ℕ) : Submodule R (List P → A) where
  carrier := {f | ∀ ⦃a⦄, f a ≠ 0 → F a ∧ a.length = n}
  zero_mem' := fun _ h => (h rfl).elim
  add_mem' := by
    intro f g hf hg a h
    by_cases hz : f a = 0
    · exact hg (fun hh => h (by simp [hz,hh]))
    exact hf hz
  smul_mem' _ _ hf _ h := hf (fun hh => h (by simp [hh]))

variable {n : ℕ} {f : List P → A}

theorem Ordered.expansion (h : Ordered F) (hf : f ∈ chain R A F n) :
    f = ∑ a ∈ h.finite.toFinset, column a (f a) := by
  funext b
  rw [Finset.sum_apply (M := fun _ : List P => A) b h.finite.toFinset (fun a => column a (f a))]
  by_cases hb : F b
  · rw [sum_eq_single_of_mem b (h.finite.mem_toFinset.mpr hb)]
    · simp [column]
    · intro a _ he
      simp [column,Ne.symm he]
  · have hz : f b = 0 := Classical.byContradiction fun hn => hb (hf hn).1
    rw [hz]
    refine (sum_eq_zero fun a ha => ?_).symm
    have hn : b ≠ a := fun he => hb (he.symm ▸ h.finite.mem_toFinset.mp ha)
    simp [column,hn]

theorem Ordered.previous (h : Ordered F) (hf : f ∈ chain R A F (n+1)) :
    deletion f ∈ chain R A F n := by
  intro a ha
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero ha
  have hn := right_ne_zero_of_smul he
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hs,hl⟩ := hf hx
  refine ⟨h.closed ?_ hs,?_⟩
  · have hs := ((List.Sublist.refl (a.drop i)).cons x).append_left (a.take i)
    rwa [List.take_append_drop] at hs
  · rw [List.length_append,List.length_cons,List.length_take,List.length_drop] at hl
    omega

theorem Ordered.square (h : Ordered F) (hf : f ∈ chain R A F n) :
    deletion (deletion f) = 0 := by
  change boundary R A P (boundary R A P f) = 0
  rw [h.expansion hf,map_sum,map_sum]
  exact sum_eq_zero fun a _ => square_column a (f a)

end Simplicial

end
end CommutingLifts.LieVertices.Relative
