module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Base change of principal cyclic modules
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TorsionBase
noncomputable section

open TensorProduct

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S] (a : R)

/-- A cyclic factor extends along any homomorphism of commutative rings. -/
def principal : S ⊗[R] (R ⧸ Ideal.span {a}) ≃ₗ[S] S ⧸ Ideal.span {algebraMap R S a} :=
  (Ideal.quotMapEquivTensorQuot (I := Ideal.span {a}) S).symm.trans
    (Submodule.quotEquivOfEq _ _ (by rw [Ideal.map_span,Set.image_singleton]))

@[simp] theorem principal_tmul (s : S) (r : R) :
    principal S a (s ⊗ₜ[R] Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk _ (r • s) := by
  rfl

end
end CommutingLifts.LieVertices.TorsionBase
