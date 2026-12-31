module

public import CommutingLifts.LieVerticesLocalSplitDiscard

/-!
# Split off an invertible diagonal block and compress onto its complement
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
variable {i : I} (h : Function.Bijective (d.corner i))

def kept : M i →ₗ[R] T :=
  (d.col i).comp (LinearEquiv.ofBijective (d.corner i) h).symm.toLinearMap

theorem kept_move : d.kept h ∈ MapLift.hom (σ i) τ := by
  have he := inv_move (LinearEquiv.ofBijective (d.corner i) h) (d.corner_move i)
  intro g x
  rw [kept,LinearMap.comp_apply,LinearMap.comp_apply,he g,d.col_move i g]

theorem kept_fix (x : M i) : E (d.kept h x) = d.kept h x := d.col_fix i _

theorem row_kept (x : M i) : d.row i (d.kept h x) = x :=
  (LinearEquiv.ofBijective (d.corner i) h).apply_symm_apply x

def rest : T →ₗ[R] T := E - (d.kept h).comp (d.row i)

theorem rest_apply (x : T) : d.rest h x = E x - d.kept h (d.row i x) := rfl

theorem rest_move : d.rest h ∈ MapLift.hom τ τ := by
  intro g x
  rw [rest_apply,rest_apply,d.move g x,d.row_move i g,d.kept_move h g,map_sub]

theorem rest_fix (x : T) : E (d.rest h x) = d.rest h x := by
  rw [rest_apply,map_sub,d.idempotent,d.kept_fix]

theorem rest_pre (x : T) : d.rest h (E x) = d.rest h x := by
  rw [rest_apply,d.idempotent,d.row_fix,rest_apply]

theorem row_rest (x : T) : d.row i (d.rest h x) = 0 := by
  rw [rest_apply,map_sub,d.row_fix,d.row_kept,sub_self]

theorem rest_kept (x : M i) : d.rest h (d.kept h x) = 0 := by
  rw [rest_apply,d.kept_fix,d.row_kept,sub_self]

theorem rest_idem (x : T) : d.rest h (d.rest h x) = d.rest h x := by
  rw [rest_apply,d.rest_fix,d.row_rest,map_zero,sub_zero]

end Expansion

end
end CommutingLifts.LieVertices.LocalSplit
