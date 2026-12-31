module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Base change and localization of the actual cokernel
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TorsionBase
noncomputable section

open TensorProduct

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (F : M →ₗ[R] N)

/-- Right exactness identifies the tensor of the cokernel with the
cokernel of the base change, for an arbitrary linear map. -/
def cokernel : S ⊗[R] (N ⧸ LinearMap.range F) ≃ₗ[S]
    (S ⊗[R] N) ⧸ LinearMap.range (F.baseChange S) :=
  (AlgebraTensorModule.tensorQuotientEquiv (R := R) S R S F.range).trans
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_baseChange F).symm)

@[simp] theorem cokernel_tmul (s : S) (x : N) :
    cokernel S F (s ⊗ₜ[R] Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (s ⊗ₜ[R] x) := rfl

/-- The coefficient extension on the presented module. -/
def extend : (N ⧸ LinearMap.range F) →ₗ[R]
    (S ⊗[R] N) ⧸ LinearMap.range (F.baseChange S) :=
  ((cokernel S F).restrictScalars R).toLinearMap.comp
    (TensorProduct.mk R S _ 1)

@[simp] theorem extend_mk (x : N) :
    extend S F (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((1 : S) ⊗ₜ[R] x) := rfl

theorem extend_localized (D : Submonoid R) [IsLocalization D S] :
    IsLocalizedModule D (extend S F) :=
  IsLocalizedModule.of_linearEquiv D (TensorProduct.mk R S _ 1)
    ((cokernel S F).restrictScalars R)

end
end CommutingLifts.LieVertices.TorsionBase
