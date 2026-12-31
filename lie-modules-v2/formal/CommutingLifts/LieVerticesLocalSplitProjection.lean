module

public import CommutingLifts.LieVerticesLocalSplitBasic

/-!
# Equivariant projectors and the diagonal corner of a chosen term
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

variable (d : Expansion τ σ E s)

include d in
theorem idempotent (x : T) : E (E x) = E x := by
  rw [← d.total x,map_sum]
  exact sum_congr rfl fun i _ => d.col_fix i _

include d in
theorem move : E ∈ MapLift.hom τ τ := by
  intro g x
  rw [← d.total (τ g x),← d.total x,map_sum]
  apply sum_congr rfl
  intro i _
  rw [d.row_move i g x,d.col_move i g]

def corner (i : I) : M i →ₗ[R] M i := (d.row i).comp (d.col i)

theorem corner_move (i : I) : d.corner i ∈ MapLift.hom (σ i) (σ i) := by
  intro g x
  rw [corner,LinearMap.comp_apply,LinearMap.comp_apply,d.col_move i g,d.row_move i g]

def other (i : I) : M i →ₗ[R] M i := LinearMap.id - d.corner i

theorem other_move (i : I) : d.other i ∈ MapLift.hom (σ i) (σ i) := by
  intro g x
  change σ i g x - d.corner i (σ i g x) = σ i g (x - d.corner i x)
  rw [d.corner_move i g,map_sub]

theorem remainder {i : I} (hi : i ∈ s) (x : T) :
    ∑ j ∈ s.erase i, d.col j (d.row j x) = E x - d.col i (d.row i x) := by
  rw [← d.total x,eq_sub_iff_add_eq]
  exact sum_erase_add _ _ hi

end Expansion

end
end CommutingLifts.LieVertices.LocalSplit
