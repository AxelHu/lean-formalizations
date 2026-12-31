module

public import CommutingLifts.LieVerticesLocalSplitExchange

/-!
# Realization of a selected family by actual equivariant coordinates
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

namespace Diagonal

variable (d : Diagonal τ σ LinearMap.id s)

theorem recover (x : T) : (∑ i : s, d.col i.val (d.row i.val x)) = x := by
  change ∑ i ∈ s.attach, d.col i.val (d.row i.val x) = x
  exact (sum_attach s (fun i => d.col i (d.row i x))).trans (d.total x)

theorem evaluate (y : ∀ i : s, M i.val) (i : s) :
    d.row i.val (∑ j : s, d.col j.val (y j)) = y i := by
  rw [map_sum,sum_eq_single_of_mem i (mem_univ i)]
  · exact d.same _ i.property _
  intro j _ hj
  exact d.cross _ i.property _ j.property (fun h => hj (Subtype.ext h.symm)) _

def components : Higher.Components τ (fun i : s => σ i.val) where
  e := {
    toFun := fun x i => d.row i.val x
    invFun := fun y => ∑ j : s, d.col j.val (y j)
    left_inv := d.recover
    right_inv := fun y => funext (d.evaluate y)
    map_add' := fun x y => funext fun i => map_add (d.row i.val) x y
    map_smul' := fun r x => funext fun i => map_smul (d.row i.val) r x }
  move g x i := d.row_move i.val g x

end Diagonal

end
end CommutingLifts.LieVertices.LocalSplit
