module

public import CommutingLifts.LieVerticesLocalSplitProjection

/-!
# Elimination when the complementary diagonal block is invertible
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
variable {i : I} (h : Function.Bijective (d.other i))

/-- Inverse to the discarded corner on its own coefficient space. -/
def back := (LinearEquiv.ofBijective (d.other i) h).symm.toLinearMap

theorem back_apply (x : M i) : d.back h (d.other i x) = x :=
  (LinearEquiv.ofBijective (d.other i) h).symm_apply_apply x

theorem back_move : d.back h ∈ MapLift.hom (σ i) (σ i) :=
  inv_move (LinearEquiv.ofBijective (d.other i) h) (d.other_move i)

/-- The elementary correction acts on the original retract, without changing
its space or its group action. -/
def correct : T →ₗ[R] T := LinearMap.id + (d.col i).comp ((d.back h).comp (d.row i))

theorem correct_apply (x : T) :
    d.correct h x = x + d.col i (d.back h (d.row i x)) := rfl

theorem correct_move : d.correct h ∈ MapLift.hom τ τ := by
  intro g x
  rw [correct_apply,correct_apply,d.row_move i g,d.back_move h g,d.col_move i g,map_add]

theorem correct_fix (j : I) (x : M j) : E (d.correct h (d.col j x)) = d.correct h (d.col j x) := by
  rw [correct_apply,map_add,d.col_fix j,d.col_fix i]

theorem correct_remainder (x : T) :
    d.correct h (E x - d.col i (d.row i x)) = E x := by
  have he : d.row i (E x - d.col i (d.row i x)) = d.other i (d.row i x) := by
    rw [map_sub,d.row_fix]
    rfl
  rw [correct_apply,he,back_apply,sub_add_cancel]

def discard (hi : i ∈ s) : Expansion τ σ E (s.erase i) where
  col j := (d.correct h).comp (d.col j)
  row := d.row
  col_move j g x := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,d.col_move j g,d.correct_move h g]
  row_move := d.row_move
  col_fix := d.correct_fix h
  row_fix := d.row_fix
  total x := by
    simp only [LinearMap.comp_apply,← map_sum]
    rw [d.remainder hi,d.correct_remainder h]

end Expansion

end
end CommutingLifts.LieVertices.LocalSplit
