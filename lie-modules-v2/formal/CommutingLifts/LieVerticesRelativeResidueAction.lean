module
public import CommutingLifts.LieVerticesRelativeModularSymmetry

/-!
# The affine stabilizer on the fixed-by-norm quotient in actual coordinates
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


open TensorProduct

variable (hp : (p : R) = 0) (U : Submodule (ZMod p) V) (g : Stabilizer p U)

theorem direction_address (a : List (Space (ZMod p) V)) :
    (a.map (interval (snd_onto p) (snd_axis p)).up).map (g.direction (into_plane p U)).perm =
      (a.map (linearSymmetry p U g).perm).map (interval (snd_onto p) (snd_axis p)).up := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro x _
  exact congrArg toDual (change_comap _ _ _
    (induced_at (snd_onto p) (snd_axis p) (g.linear (into_plane p U)).e
      (g.axis (into_plane p U))) (ofDual x))

theorem modularDirections_symmetry (x : fixed p R U) :
    modularDirections p R hp U (Submodule.Quotient.mk (fixedSymmetry p R U g x)) =
      shortCoeffs _ _ ((quotientSymmetry p U g).pull R R)
        ((linearSymmetry p U g).pullShort R _
          (modularDirections p R hp U (Submodule.Quotient.mk x))) := by
  let := Fintype.ofFinite (direction p U)
  let m := standard (ZMod p) V
  let h := into_plane p U
  let hq : (Fintype.card (ZMod p) : R) = 0 := by rw [ZMod.card,hp]
  let read := fun f : fixed p R U => m.modularQuotient R hq h (Submodule.Quotient.mk f)
  apply Subtype.ext
  funext a
  let c := interval (π := LinearMap.snd (ZMod p) (ZMod p) V) (snd_onto p) (snd_axis p)
  change projection p R U ((read (fixedSymmetry p R U g x)).val (a.map c.up)) =
    (quotientSymmetry p U g).pull R R
      (projection p R U ((read x).val ((a.map (linearSymmetry p U g).perm).map c.up)))
  have he := g.modular_at hq h x (a.map c.up)
  dsimp only [c,h] at he
  rw [direction_address] at he
  exact (congrArg (projection p R U) he).trans (projection_symmetry p R U g _)

theorem modularQuotient_symmetry (x : fixed p R U) :
    modularQuotient p R hp U (Submodule.Quotient.mk (fixedSymmetry p R U g x)) =
      TensorProduct.congr ((quotientSymmetry p U g).pull R R)
        ((linearSymmetry p U g).pullShort R R)
        (modularQuotient p R hp U (Submodule.Quotient.mk x)) := by
  apply (residueTensor p R U).injective
  unfold residueTensor
  rw [Motion.transport]
  simp only [modularQuotient,LinearEquiv.trans_apply,residueTensor,LinearEquiv.apply_symm_apply]
  exact modularDirections_symmetry p R hp U g x

end Affine

end
end CommutingLifts.LieVertices.Relative
