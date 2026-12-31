module
public import CommutingLifts.LieVerticesRelativeShortCoefficients
public import CommutingLifts.LieVerticesRelativeTensor

/-!
# The natural tensor description of truncated cycles
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {R A B I : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]


open TensorProduct

variable [Fintype I]

def shortTensor (E Y : P) (e : A ≃ₗ[R] (I → R)) :
    A ⊗[R] truncated R R E Y ≃ₗ[R] truncated R A E Y :=
  (TensorProduct.comm R A (truncated R R E Y)).trans
    ((TensorProduct.congr (LinearEquiv.refl R (truncated R R E Y)) e).trans
      ((TensorProduct.piScalarRight R R (truncated R R E Y) I).trans
        (shortCoordinates E Y e).symm))

theorem shortTensor_pure (E Y : P) (e : A ≃ₗ[R] (I → R))
    (u : A) (f : truncated R R E Y) (s : List P) :
    (shortTensor E Y e (u ⊗ₜ[R] f)).val s = f.val s • u := by
  let t := (LinearMap.id : R →ₗ[R] R).smulRight u
  suffices shortTensor E Y e (u ⊗ₜ[R] f) = shortMap E Y t f by rw [this]; rfl
  apply (shortCoordinates E Y e).injective
  simp only [shortTensor,LinearEquiv.trans_apply,TensorProduct.comm_tmul,
    TensorProduct.congr_tmul,LinearEquiv.refl_apply,LinearEquiv.apply_symm_apply,
    TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul]
  funext i
  apply Subtype.ext
  funext a
  change e u i * f.val a = e (f.val a • u) i
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem shortTensor_natural (E Y : P) (e : A ≃ₗ[R] (I → R))
    (v : A ≃ₗ[R] A) (z : A ⊗[R] truncated R R E Y) :
    shortTensor E Y e (TensorProduct.congr v (LinearEquiv.refl R _) z) =
      shortCoeffs E Y v (shortTensor E Y e z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul u f =>
    apply Subtype.ext
    funext a
    rw [TensorProduct.congr_tmul,LinearEquiv.refl_apply,shortTensor_pure,
      shortCoeffs_at,shortTensor_pure,map_smul]

end
end CommutingLifts.LieVertices.Relative
