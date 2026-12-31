module

public import CommutingLifts.LieVerticesMapInduceBaseBasis
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Actual scalar extension through the dual and tensor product
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset
open scoped Classical

open Module
open scoped TensorProduct

namespace Change

variable {S X Y U V : Type} [CommRing S]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
    [Module S U] [Module S V]
    {a : X →ₗ[ℤ] U} {b : Y →ₗ[ℤ] V}

def basis (ha : IsBaseChange S a) {I : Type} (d : Basis I ℤ X) : Basis I S U :=
  (d.baseChange S).map ha.equiv

theorem basis_at (ha : IsBaseChange S a) {I : Type} (d : Basis I ℤ X) (i : I) :
    basis ha d i = a (d i) := by
  rw [basis,Basis.map_apply,Basis.baseChange_apply,IsBaseChange.equiv_tmul,one_smul]

/-- Apply the original integer functional, then the coefficient map. -/
def dual (ha : IsBaseChange S a) : Dual ℤ X →ₗ[ℤ] Dual S U :=
  AddMonoidHom.toIntLinearMap
    { toFun l := ha.lift ((Algebra.linearMap ℤ S).comp l)
      map_zero' := by
        apply ha.algHom_ext
        intro x
        rw [IsBaseChange.lift_eq]
        simp
      map_add' l k := by
        apply ha.algHom_ext
        intro x
        rw [LinearMap.add_apply,IsBaseChange.lift_eq,IsBaseChange.lift_eq,IsBaseChange.lift_eq]
        simp }

theorem dual_at (ha : IsBaseChange S a) (l : Dual ℤ X) (x : X) :
    dual ha l (a x) = (l x : S) := ha.lift_eq ((Algebra.linearMap ℤ S).comp l) x

theorem dual_base [Free ℤ X] [Module.Finite ℤ X] (ha : IsBaseChange S a) :
    IsBaseChange S (dual ha) := by
  let d := Free.chooseBasis ℤ X
  apply MapInduce.base_of_basis d.dualBasis (basis ha d).dualBasis
  intro i
  apply (basis ha d).ext
  intro j
  rw [Basis.dualBasis_apply_self,basis_at,dual_at,Basis.dualBasis_apply_self]
  split <;> simp

def tensor (a : X →ₗ[ℤ] U) (b : Y →ₗ[ℤ] V) :
    X ⊗[ℤ] Y →ₗ[ℤ] U ⊗[S] V :=
  (TensorProduct.mapOfCompatibleSMul S ℤ ℤ U V).comp (TensorProduct.map a b)

theorem tensor_pure (x : X) (y : Y) :
    tensor (S := S) a b (x ⊗ₜ[ℤ] y) = a x ⊗ₜ[S] b y := by
  exact (congrArg (TensorProduct.mapOfCompatibleSMul S ℤ ℤ U V)
    (TensorProduct.map_tmul a b x y)).trans
    (TensorProduct.mapOfCompatibleSMul_tmul S ℤ ℤ U V _ _)

theorem tensor_base [Free ℤ X] [Free ℤ Y] (ha : IsBaseChange S a) (hb : IsBaseChange S b) :
    IsBaseChange S (tensor (S := S) a b) := by
  let d := Free.chooseBasis ℤ X
  let e := Free.chooseBasis ℤ Y
  apply MapInduce.base_of_basis (d.tensorProduct e) ((basis ha d).tensorProduct (basis hb e))
  rintro ⟨i,j⟩
  rw [Basis.tensorProduct_apply,Basis.tensorProduct_apply,basis_at,basis_at]
  exact tensor_pure (a := a) (b := b) _ _

end Change

end
end CommutingLifts.LieVertices.AffineRegular
