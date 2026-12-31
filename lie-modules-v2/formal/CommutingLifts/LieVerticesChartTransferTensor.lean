module

public import CommutingLifts.LieVerticesCycleCountBase
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# The localized tensor product of the two coefficient modules
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

open TensorProduct

variable {R A U : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (S M : Type) [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] [Module S U] [IsScalarTower R S U] (f : A →ₗ[R] U)

/-- Localize the first factor and then move the scalar extension of the
second factor into the tensor product over the new coefficient ring. -/
def tensor : A ⊗[R] M →ₗ[R] U ⊗[S] (S ⊗[R] M) :=
  ((AlgebraTensorModule.cancelBaseChange R S S U M).symm.restrictScalars R).toLinearMap.comp
    (AlgebraTensorModule.rTensor R M f)

@[simp] theorem tensor_tmul (x : A) (y : M) :
    tensor S M f (x ⊗ₜ[R] y) = f x ⊗ₜ[S] ((1 : S) ⊗ₜ[R] y) := by
  rw [tensor,LinearMap.comp_apply,AlgebraTensorModule.rTensor_tmul]
  exact AlgebraTensorModule.cancelBaseChange_symm_tmul R S S _ _

/-- This tensor localization needs no freeness hypothesis on either factor. -/
theorem tensor_localized (D : Submonoid R) [IsLocalizedModule D f] :
    IsLocalizedModule D (tensor S M f) :=
  IsLocalizedModule.of_linearEquiv D (AlgebraTensorModule.rTensor R M f)
    ((AlgebraTensorModule.cancelBaseChange R S S U M).symm.restrictScalars R)

end
end CommutingLifts.LieVertices.ChartTransfer
