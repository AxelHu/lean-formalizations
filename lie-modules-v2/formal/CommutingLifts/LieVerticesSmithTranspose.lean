module

public import CommutingLifts.LieVerticesSmithInverse
public import CommutingLifts.LieVerticesSmithSignedBound
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Transposition and the left signed permutation module

Transposing a scaled inverse preserves the scalar. The transpose
of pullback has the required signs on the permuted basis.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra Matrix Signs
open scoped Matrix

variable {G X : Type} [Group G] [MulAction G X] [Fintype X]

theorem transpose_bound {F T : End ℤ (X → ℤ)} {k : ℤ} (h : Bound k F.range)
    (ht : LinearMap.toMatrix' T = (LinearMap.toMatrix' F)ᵀ) :
    Bound k T.range := by
  obtain ⟨B,hB⟩ := scaled_inverse (F := F) (k := k) (Pi.basisFun ℤ X) h
  let C := LinearMap.toMatrix'.symm (LinearMap.toMatrix' B)ᵀ
  have hc : LinearMap.toMatrix' C = (LinearMap.toMatrix' B)ᵀ :=
    LinearMap.toMatrix'.apply_symm_apply _
  have he : T * C * T = k • T := by
    apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_mul,LinearMap.toMatrix'_mul,ht,hc,map_smul,ht]
    have ha := congrArg (fun U : End ℤ (X → ℤ) => (LinearMap.toMatrix' U)ᵀ) hB
    rw [LinearMap.toMatrix'_mul,LinearMap.toMatrix'_mul,map_smul,
      transpose_mul,transpose_mul,transpose_smul,← mul_assoc] at ha
    exact ha
  exact bound_of_inverse he

variable (s : Signs G X) (R : Type) [CommRing R]

theorem step_transpose (g : G) :
    LinearMap.toMatrix' (s.step R g⁻¹) = (LinearMap.toMatrix' (s.step R g))ᵀ := by
  ext i j
  rw [transpose_apply,LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply,
    step_apply,step_apply,Pi.single_apply,Pi.single_apply]
  by_cases hi : i = g • j
  · subst i
    rw [s.inverse,inv_smul_smul]
    simp
  · have h : g⁻¹ • i ≠ j := fun he => hi ((smul_inv_smul g i).symm.trans
      (congrArg (fun x => g • x) he))
    rw [ite_eq_right h,ite_eq_right (Ne.symm hi),smul_zero,smul_zero]

theorem action_transpose (w : A ℤ G) :
    LinearMap.toMatrix' (s.push R w) = (LinearMap.toMatrix' (s.pull R w))ᵀ := by
  induction w using MonoidAlgebra.induction_on with
  | of g => rw [push_basis,pull_basis,step_transpose]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,transpose_add,ha,hb]
  | smul r a ha => rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,transpose_smul,ha]

theorem push_bound {w : A ℤ G} {k : ℤ} (h : Bound k (s.pull ℤ w).range) :
    Bound k (s.push ℤ w).range :=
  transpose_bound h (action_transpose s ℤ w)

end
end CommutingLifts.LieVertices.Smith
