module

public import CommutingLifts.LieVerticesLocalSplitMerge

/-!
# Finite diagonal elimination for equivariant projections
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

variable {R G T I : Type} [CommRing R] [Group G] [AddCommGroup T] [Module R T]
    {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {τ : Representation R G T} {σ : ∀ i, Representation R G (M i)}
    {E : T →ₗ[R] T} {s : Finset I}

namespace Expansion

/-- A direct summand chooses a subfamily. No finiteness or prior decomposition
of the summand is imposed, and the scalar ring need not be local. -/
theorem diagonalize (d : Expansion τ σ E s) (h : ∀ i ∈ s, Local (σ i)) :
    ∃ J : Finset I, J ⊆ s ∧ Nonempty (Diagonal τ σ E J) := by
  induction s using Finset.induction_on generalizing E with
  | empty =>
    exact ⟨∅,Subset.rfl,⟨⟨d,fun _ h => (notMem_empty _ h).elim,
      fun _ h => (notMem_empty _ h).elim⟩⟩⟩
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Local (σ j) := fun j hj => h j (mem_insert_of_mem hj)
    have hmem := mem_insert_self i s
    rcases h i hmem _ (d.corner_move i) with hu | hu
    · have dt := d.tail hu hmem
      rw [erase_insert hi] at dt
      obtain ⟨J,hJ,⟨a⟩⟩ := ih dt hs
      exact ⟨insert i J,insert_subset_insert i hJ,⟨d.merge hu a (fun e => hi (hJ e))⟩⟩
    have dt := d.discard hu hmem
    rw [erase_insert hi] at dt
    obtain ⟨J,hJ,a⟩ := ih dt hs
    exact ⟨J,hJ.trans (subset_insert _ _),a⟩

end Expansion

end
end CommutingLifts.LieVertices.LocalSplit
