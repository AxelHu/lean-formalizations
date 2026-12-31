module
public import CommutingLifts.LieVerticesRelativeActualLine

/-!
# Literal permutation tensor blocks and their augmentation maps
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

variable {U : Submodule (ZMod p) V}


abbrev block (H : Complements p U) := (V ⧸ H.val → R) ⊗[R] M p R (V ⧸ U)

def unpack (H : Complements p U) [Fintype (V ⧸ H.val)] :
    block p R H ≃ₗ[R] (V ⧸ H.val → M p R (V ⧸ U)) :=
  (TensorProduct.comm R _ _).trans (TensorProduct.piScalarRight R R _ _)

theorem unpack_pure (H : Complements p U) [Fintype (V ⧸ H.val)]
    (f : V ⧸ H.val → R) (a : M p R (V ⧸ U)) :
    unpack p R H (f ⊗ₜ[R] a) = fun q => f q • a := by
  rw [unpack,LinearEquiv.trans_apply,TensorProduct.comm_tmul,
    TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul]

def augmentBlock (H : Complements p U) [Fintype (V ⧸ H.val)] :
    block p R H →ₗ[R] M p R (V ⧸ U) :=
  (Coordinates.total R _ _).comp (unpack p R H).toLinearMap

theorem augmentBlock_pure (H : Complements p U) [Fintype (V ⧸ H.val)]
    (f : V ⧸ H.val → R) (a : M p R (V ⧸ U)) :
    augmentBlock p R H (f ⊗ₜ[R] a) = (∑ q, f q) • a := by
  change (∑ q, unpack p R H (f ⊗ₜ[R] a) q) = _
  rw [unpack_pure,sum_smul]

def permute (H : Complements p U) (v : V) : (V ⧸ H.val → R) ≃ₗ[R] (V ⧸ H.val → R) :=
  LinearEquiv.funCongrLeft R R (Equiv.addRight (H.val.mkQ v))

def tensorMove (H : Complements p U) (v : V) : block p R H ≃ₗ[R] block p R H :=
  TensorProduct.congr (permute p R H v) (translation p R (U.mkQ v))

theorem unpack_action (H : Complements p U) [Fintype (V ⧸ H.val)]
    (v : V) (z : block p R H) (q : V ⧸ H.val) :
    unpack p R H (tensorMove p R H v z) q =
      translation p R (U.mkQ v) (unpack p R H z (q + H.val.mkQ v)) := by
  induction z using TensorProduct.inductionOn with
  | tmul f a =>
    rw [tensorMove,TensorProduct.congr_tmul,unpack_pure,unpack_pure,map_smul]
    rfl
  | add x y hx hy =>
    rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,map_add,hx,hy]

theorem augmentBlock_action (H : Complements p U) [Fintype (V ⧸ H.val)]
    (v : V) (z : block p R H) :
    augmentBlock p R H (tensorMove p R H v z) =
      translation p R (U.mkQ v) (augmentBlock p R H z) := by
  change (∑ q, unpack p R H (tensorMove p R H v z) q) =
    translation p R (U.mkQ v) (∑ q, unpack p R H z q)
  simp_rw [unpack_action]
  rw [← map_sum]
  exact congrArg _ (Equiv.sum_comp (Equiv.addRight (H.val.mkQ v)) (unpack p R H z))

end Affine

end
end CommutingLifts.LieVertices.Relative
