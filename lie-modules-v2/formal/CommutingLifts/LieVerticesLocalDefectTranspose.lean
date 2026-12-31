module
public import CommutingLifts.LieVerticesLocalDefectDual
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Transposed matrices on two free lattices in chosen bases
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalDefect
noncomputable section

open Finset
open scoped Classical

open Module TensorProduct

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]

open scoped Matrix

variable {B ι : Type} [AddCommGroup B] [Module R B] [Fintype ι] [DecidableEq ι]
    (u : Basis ι R A) (v : Basis ι R B) (F : Module.End R A) (T : Module.End R B)

def pairing : B ≃ₗ[R] Dual R A := v.repr.trans u.dualBasis.repr.symm

theorem pairing_at (y : B) (j : ι) : pairing u v y (u j) = v.repr y j := by
  rw [← u.dualBasis_repr,pairing,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

theorem pairing_basis (i : ι) : pairing u v (v i) = u.dualBasis i := by
  apply u.dualBasis.repr.injective
  rw [pairing,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,Basis.repr_self,
    Basis.repr_self]

theorem transpose_pairing (ht : LinearMap.toMatrix v v T = (LinearMap.toMatrix u u F)ᵀ)
    (y : B) (x : A) : pairing u v (T y) x = pairing u v y (F x) := by
  let e := pairing u v
  suffices e.toLinearMap.comp T = F.dualMap.comp e.toLinearMap from
    LinearMap.congr_fun (LinearMap.congr_fun this y) x
  apply v.ext
  intro i
  apply u.ext
  intro j
  change pairing u v (T (v i)) (u j) = pairing u v (v i) (F (u j))
  rw [pairing_at,pairing_basis,Basis.dualBasis_apply,← LinearMap.toMatrix_apply,
    ← LinearMap.toMatrix_apply,ht,Matrix.transpose_apply]

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A]

def transposeCokernel (ht : LinearMap.toMatrix v v T = (LinearMap.toMatrix u u F)ᵀ) :
    (A ⧸ F.range) ≃ₗ[R] (B ⧸ T.range) :=
  adjointCokernel F T (pairing u v) (transpose_pairing u v F T ht)

def transposeTorsion (ht : LinearMap.toMatrix v v T = (LinearMap.toMatrix u u F)ᵀ) :
    Submodule.torsion R (A ⧸ F.range) ≃ₗ[R] Submodule.torsion R (B ⧸ T.range) :=
  torsionCongr (transposeCokernel u v F T ht)

def transposePiTorsion (F T : Module.End R (ι → R))
    (ht : LinearMap.toMatrix' T = (LinearMap.toMatrix' F)ᵀ) :
    Submodule.torsion R ((ι → R) ⧸ F.range) ≃ₗ[R] Submodule.torsion R ((ι → R) ⧸ T.range) :=
  transposeTorsion (Pi.basisFun R ι) (Pi.basisFun R ι) F T ht

end
end CommutingLifts.LieVertices.LocalDefect
