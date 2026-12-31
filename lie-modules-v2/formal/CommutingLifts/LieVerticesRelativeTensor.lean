module
public import CommutingLifts.LieVerticesRelativeFrames
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Canonical tensor products and the relative building join over arbitrary rings
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

open TensorProduct

def tensor (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (hy : Y ≤ E) :
    A ⊗[R] (St R E Y) ≃ₗ[R] top R A E Y :=
  let d := Classical.choice (Frame.exists_frame hy)
  (TensorProduct.congr (LinearEquiv.refl R A) (d.coords R R)).trans
    ((TensorProduct.piScalarRight R R A d.Index).trans (d.coords R A).symm)

theorem tensor_pure (hy : Y ≤ E) (u : A) (f : St R E Y) (a : List P) :
    (tensor R A hy (u ⊗ₜ[R] f)).val a = f.val a • u := by
  let d := Classical.choice (Frame.exists_frame hy)
  let t : R →ₗ[R] A := (LinearMap.id : R →ₗ[R] R).smulRight u
  suffices tensor R A hy (u ⊗ₜ[R] f) = coeffMap E Y t f by rw [this]; rfl
  apply (d.coords R A).injective
  unfold tensor
  dsimp only [LinearEquiv.trans_apply]
  rw [TensorProduct.congr_tmul,LinearEquiv.apply_symm_apply,
    TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul]
  rfl

variable {D : P}

/-- In the affine example D is the annihilator of U and Y the line of constants.
The first factor is the affine quotient, the second the relative building. -/
def joinTensor (R : Type) [CommRing R] (hy : Y ≤ D) (hd : D ≤ E) :
    St R E Y ≃ₗ[R] (St R D Y) ⊗[R] (St R E D) :=
  (join R R hy hd).trans (tensor R (St R D Y) hd).symm

theorem join_pure (hy : Y ≤ D) (hd : D ≤ E) (f : St R D Y) (g : St R E D)
    (ha : Chamber E D a) (hb : Chamber D Y b) :
    ((joinTensor R hy hd).symm (f ⊗ₜ[R] g)).val (a ++ raiseBy (finish ⊥ a) b) =
      g.val a * f.val b := by
  rw [← join_apply hy hd _ ha hb]
  change ((join R R hy hd ((join R R hy hd).symm
    (tensor R (St R D Y) hd (f ⊗ₜ[R] g)))).val a).val b = _
  rw [LinearEquiv.apply_symm_apply,tensor_pure]
  rfl

theorem tensor_transport (m : Motion E Y) (hy : Y ≤ E) (v : A ≃ₗ[R] A)
    (z : A ⊗[R] (St R E Y)) :
    tensor R A hy (TensorProduct.congr v (m.pull R R) z) =
      coeffEquiv E Y v (m.pull R A (tensor R A hy z)) := by
  induction z using TensorProduct.inductionOn with
  | add a b h₁ h₂ => simp only [map_add,h₁,h₂]
  | tmul u f =>
    apply Subtype.ext
    funext a
    rw [TensorProduct.congr_tmul,tensor_pure]
    change f.val (a.map m.perm) • v u =
      v ((tensor R A hy (u ⊗ₜ[R] f)).val (a.map m.perm))
    rw [tensor_pure,map_smul]

theorem Motion.join_tensor_natural (m : Motion E Y) (hm : m.perm D = D)
    (hy : Y ≤ D) (hd : D ≤ E) (f : St R E Y) :
    joinTensor R hy hd (m.pull R R f) =
      TensorProduct.congr ((m.lower hm).pull R R) ((m.upper hm).pull R R)
        (joinTensor R hy hd f) := by
  apply (tensor R (St R D Y) hd).injective
  rw [tensor_transport]
  simp only [joinTensor,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact m.join_natural hm hy hd f

end
end CommutingLifts.LieVertices.Relative
