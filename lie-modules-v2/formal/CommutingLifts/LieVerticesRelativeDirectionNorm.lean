module
public import CommutingLifts.LieVerticesRelativeLinearFactor

/-!
# The norm written as a sum over the original direction U
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry Primal

namespace Affine

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {G V W : Type} [Group G]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V] [Module (ZMod p) W]

open scoped Flags.Flat.Shift

variable [Finite V] [Finite W]


open scoped TensorProduct

def translation (v : V) : M p R V ≃ₗ[R] M p R V :=
  ((moves p V).move (parameter p V v)).pull R R

theorem translation_rep (s : Flags.Flat.Shift G V) (g : G) :
    rep p R s g = (translation p R (s.move g⁻¹)).toLinearMap := rfl

theorem translation_add (u v : V) (x : M p R V) :
    translation p R (u+v) x = translation p R u (translation p R v x) := by
  apply Subtype.ext
  funext a
  change x.val ((moves p V).send (parameter p V (u+v)) a) =
    x.val ((moves p V).send (parameter p V v) ((moves p V).send (parameter p V u) a))
  rw [map_add,Translations.send_add]

theorem translation_zero (x : M p R V) : translation p R (0 : V) x = x := by
  apply Subtype.ext
  funext a
  change x.val ((moves p V).send (parameter p V 0) a) = x.val a
  rw [map_zero,Translations.send_zero]

abbrev fixed (U : Submodule (ZMod p) V) : Submodule R (M p R V) :=
  (standard (ZMod p) V).invariants R (into_plane p U)

def norm (U : Submodule (ZMod p) V) : M p R V →ₗ[R] M p R V :=
  letI := Fintype.ofFinite (direction p U)
  ((standard (ZMod p) V).action (into_plane p U) le_rfl).norm R R

theorem norm_sum (U : Submodule (ZMod p) V) [Fintype U] :
    norm p R U = ∑ v : U, (translation p R v.val).toLinearMap := by
  let := Fintype.ofFinite (direction p U)
  let g := fun w : direction p U =>
    ((((standard (ZMod p) V).action (into_plane p U) le_rfl).move w).pull R R).toLinearMap
  exact (Equiv.sum_comp (liftDirection p U).toEquiv g).symm

theorem fixed_iff (U : Submodule (ZMod p) V) (x : M p R V) :
    x ∈ fixed p R U ↔ ∀ u : U, translation p R u.val x = x := by
  rw [fixed,Origin.invariants,Translations.fixed_iff]
  exact (liftDirection p U).surjective.forall

theorem integral (U : Submodule (ZMod p) V) :
    LinearMap.range (norm p ℤ U) = fixed p ℤ U := by
  let := Fintype.ofFinite (direction p U)
  exact (standard (ZMod p) V).integral (into_plane p U)

def normFactors (U : Submodule (ZMod p) V) :
    LinearMap.range (norm p R U) ≃ₗ[R] M p R (V ⧸ U) ⊗[R] relative R U :=
  letI := Fintype.ofFinite (direction p U)
  ((standard (ZMod p) V).invariantTensor R (into_plane p U)).trans (factorsOnly p R U)

def fixedFactors (U : Submodule (ZMod p) V) :
    fixed p ℤ U ≃ₗ[ℤ] M p ℤ (V ⧸ U) ⊗[ℤ] relative ℤ U :=
  (LinearEquiv.ofEq _ _ (integral p U).symm).trans (normFactors p ℤ U)

end Affine

end
end CommutingLifts.LieVertices.Relative
