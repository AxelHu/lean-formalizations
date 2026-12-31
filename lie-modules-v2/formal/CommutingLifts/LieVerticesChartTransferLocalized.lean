module

public import CommutingLifts.LieVerticesChartTransferMain
public import CommutingLifts.LieVerticesChartTransferCohomology

/-!
# The elementary divisors of the localized global cohomology module
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

open TensorProduct

section
variable {R S G A M U : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] [Module S U] [IsScalarTower R S U]
    [Finite G] (D : Submonoid R) [IsLocalization D S]
    {ρ : Rep R G A} (τ : Rep R G M) {σ : Rep S G U}
    (f : A →ₗ[R] U) [IsLocalizedModule D f] (move : ∀ g x, f (ρ g x) = σ g (f x))

/-- The localized cohomology of the original tensor coefficients agrees
with cohomology computed from the specified first model and the base
change of the second factor. -/
def tensor_cohomology (n : ℕ) :
    S ⊗[R] GroupH (ρ.tprod τ) n ≃ₗ[S] GroupH (σ.tprod (CycleCount.baseRep S τ)) n := by
  let _ := tensor_localized S M f D
  exact cohomology D (ρ.tprod τ) (σ.tprod (CycleCount.baseRep S τ))
    (tensor S M f) (tensor_move τ f move) n
end

variable {R S G A M U X : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [Fintype G] [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] [Module S U] [IsScalarTower R S U]
    [Fintype X] [MulAction G X] {p m : ℕ} [Fact p.Prime]
    [IsDedekindDomain R] [CharZero R]
    (Q : Ideal R) [Q.IsPrime] [IsLocalization.AtPrime S Q] (hQ : (p : R) ∈ Q)
    (ρ : Rep R G A) {τ : Rep R G M} (b : Monomial τ X) (hc : ∀ g x, (b.c g x)^m = 1)
    (σ : Rep S G U) (f : A →ₗ[R] U) [IsLocalizedModule Q.primeCompl f]
    (move : ∀ g x, f (ρ g x) = σ g (f x))
    (h : ∀ {J : Type} [Group J] [Fintype J] (i : J →* G),
      Function.Injective i → IsPGroup p J → ByRestriction (PrimeLine.B p) (σ.comp i))

include hQ hc move h in
/-- The elementary divisors are those of the localization of the global
cohomology module itself. No cohomology localization is assumed. -/
theorem localized_torsion (n : ℕ) :
    HasFactors (p : S) (Character.extra S (PrimeLine.s p) m)
      (S ⊗[R] GroupH (ρ.tprod τ) (n+1)) :=
  (local_torsion Q hQ b hc σ h n).ofEquiv
    (tensor_cohomology Q.primeCompl τ f move (n+1))

include hQ hc move h in
theorem localized_model {H : Type} [AddCommGroup H] [Module R H] [Module S H]
    [IsScalarTower R S H] (n : ℕ) (j : GroupH (ρ.tprod τ) (n+1) →ₗ[R] H)
    [IsLocalizedModule Q.primeCompl j] :
    HasFactors (p : S) (Character.extra S (PrimeLine.s p) m) H :=
  (localized_torsion Q hQ ρ b hc σ f move h n).ofEquiv
    (IsLocalizedModule.isBaseChange Q.primeCompl S j).equiv.symm

end
end CommutingLifts.LieVertices.ChartTransfer
