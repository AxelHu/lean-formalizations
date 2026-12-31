module

public import CommutingLifts.LieVerticesTorsionBasePrincipal
public import CommutingLifts.LieVerticesTorsionBaseFinite
public import CommutingLifts.LieVerticesTorsionBaseComparison
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# The localized torsion comparison at a prime
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TorsionBase
noncomputable section

open TensorProduct

variable {R M N : Type*} [CommRing R] [IsDomain R] (Q : Ideal R) [Q.IsPrime]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (F : M →ₗ[R] N)

/-- Comparison at the standard model of the localization at Q. -/
def atPrime :
    Localization.AtPrime Q ⊗[R] ↥(Submodule.torsion R (N ⧸ LinearMap.range F)) ≃ₗ[Localization.AtPrime Q]
    ↥(Submodule.torsion (Localization.AtPrime Q)
      ((Localization.AtPrime Q ⊗[R] N) ⧸ LinearMap.range (F.baseChange (Localization.AtPrime Q)))) :=
  cokernelTorsion Q.primeCompl (Localization.AtPrime Q) F

@[simp] theorem atPrime_mk (s : Localization.AtPrime Q) (x : N)
    (hx : Submodule.Quotient.mk x ∈ Submodule.torsion R (N ⧸ LinearMap.range F)) :
    (atPrime Q F (s ⊗ₜ[R] ⟨Submodule.Quotient.mk x,hx⟩)).val =
      Submodule.Quotient.mk (s ⊗ₜ[R] x) :=
  cokernelTorsion_mk Q.primeCompl (Localization.AtPrime Q) F s x hx

end
end CommutingLifts.LieVertices.TorsionBase
