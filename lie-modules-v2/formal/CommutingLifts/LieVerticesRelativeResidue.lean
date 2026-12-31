module
public import CommutingLifts.LieVerticesRelativeLiteralShort
public import CommutingLifts.LieVerticesRelativeShortTensor
public import CommutingLifts.LieVerticesRelativeModularAction

/-!
# The full fixed-by-norm quotient as a tensor with the least rank removed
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

variable (hp : (p : R) = 0) (U : Submodule (ZMod p) V)

abbrev residue :=
  Subquotient (A := M p R V) (fixed p R U) (LinearMap.range (norm p R U))

def modularDirections (hp : (p : R) = 0) (U : Submodule (ZMod p) V) :
    residue p R U ≃ₗ[R] shorter p R (M p R (V ⧸ U)) U :=
  letI := Fintype.ofFinite (direction p U)
  let m := standard (ZMod p) V
  ((m.modularQuotient R (by rw [ZMod.card,hp]) (into_plane p U)).trans
    (shortFactor p R _ U)).trans (shortCoeffs _ _ (projection p R U))

def residueTensor :
    M p R (V ⧸ U) ⊗[R] shorter p R R U ≃ₗ[R] shorter p R (M p R (V ⧸ U)) U :=
  shortTensor _ _ ((coordinates p (V ⧸ U)).coords R R)

def modularQuotient (hp : (p : R) = 0) (U : Submodule (ZMod p) V) :
    residue p R U ≃ₗ[R] M p R (V ⧸ U) ⊗[R] shorter p R R U :=
  (modularDirections p R hp U).trans (residueTensor p R U).symm

theorem modularDirections_action (s : Flags.Flat.Shift G V) (g : G) (x : fixed p R U) :
    modularDirections p R hp U (Submodule.Quotient.mk (fixedRep p R U s g x)) =
      shortCoeffs _ _ (translation p R (U.mkQ (s.move g⁻¹)))
        (modularDirections p R hp U (Submodule.Quotient.mk x)) := by
  let := Fintype.ofFinite (direction p U)
  let m := standard (ZMod p) V
  let h := into_plane p U
  let v := s.move g⁻¹
  let hq : (Fintype.card (ZMod p) : R) = 0 := by rw [ZMod.card,hp]
  let read := fun f : fixed p R U => m.modularQuotient R hq h (Submodule.Quotient.mk f)
  apply Subtype.ext
  funext a
  let b := a.map (interval (snd_onto p) (snd_axis p)).up
  change projection p R U ((read (fixedRep p R U s g x)).val b) =
    translation p R (U.mkQ v) (projection p R U ((read x).val b))
  have h₁ := m.modular_move hq h (parameter p V v) x (fixedRep p R U s g x) rfl b
  exact (congrArg (projection p R U) h₁).trans (projection_move p R U v _)

theorem modularQuotient_action (s : Flags.Flat.Shift G V) (g : G) (x : fixed p R U) :
    modularQuotient p R hp U (Submodule.Quotient.mk (fixedRep p R U s g x)) =
      TensorProduct.map (rep p R (pushShift p s U.mkQ) g) (LinearMap.id (M := ↥(shorter p R R U)))
        (modularQuotient p R hp U (Submodule.Quotient.mk x)) := by
  let v := translation p R (U.mkQ (s.move g⁻¹))
  apply (residueTensor p R U).injective
  change residueTensor p R U _ =
    shortTensor _ _ ((coordinates p (V ⧸ U)).coords R R)
      (TensorProduct.congr v (LinearEquiv.refl R _) _)
  rw [shortTensor_natural]
  simp only [modularQuotient,LinearEquiv.trans_apply,residueTensor,LinearEquiv.apply_symm_apply]
  exact modularDirections_action p R hp U s g x

end Affine

end
end CommutingLifts.LieVertices.Relative
