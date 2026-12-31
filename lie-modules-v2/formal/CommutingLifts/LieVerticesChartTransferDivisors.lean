module

public import CommutingLifts.LieVerticesChartTransferAlternatives

/-!
# The elementary summands of the localized global tensor cohomology
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

open TensorProduct

section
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
/-- Explicit cyclic elementary summands of the localized global module.
The optional factor is the quotient by 1 − u for a unit u of exact order p. -/
theorem elementary_divisors (n : ℕ) :
    (∃ d : ℕ, Nonempty ((S ⊗[R] GroupH (ρ.tprod τ) (n+1)) ≃ₗ[S] (Fin d → S ⧸ Ideal.span {(p : S)}))) ∨
      (p ∣ m ∧ p ≠ 2 ∧ ∃ u : Sˣ, orderOf u = p ∧ ∃ d e : ℕ, 0 < e ∧
        Nonempty ((S ⊗[R] GroupH (ρ.tprod τ) (n+1)) ≃ₗ[S] (Fin d → S ⧸ Ideal.span {(p : S)}) ×
          (Fin e → S ⧸ Ideal.span {1 - (u : S)}))) := by
  let _ := IsLocalization.isDomain_of_le_nonZeroDivisors S Q.primeCompl_le_nonZeroDivisors
  exact alternatives (localized_torsion Q hQ ρ b hc σ f move h n)
end

variable {R G A M U X : Type} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] [Fintype X] [MulAction G X] {p m : ℕ} [Fact p.Prime]
    [IsDedekindDomain R] [CharZero R] (Q : Ideal R) [Q.IsPrime] (hQ : (p : R) ∈ Q)
    [Module (Localization.AtPrime Q) U] [IsScalarTower R (Localization.AtPrime Q) U]
    (ρ : Rep R G A) {τ : Rep R G M} (b : Monomial τ X) (hc : ∀ g x, (b.c g x)^m = 1)
    (σ : Rep (Localization.AtPrime Q) G U) (f : A →ₗ[R] U) [IsLocalizedModule Q.primeCompl f]
    (move : ∀ g x, f (ρ g x) = σ g (f x))
    (h : ∀ {J : Type} [Group J] [Fintype J] (i : J →* G),
      Function.Injective i → IsPGroup p J → ByRestriction (PrimeLine.B p) (σ.comp i))

include hQ hc move h in
/-- Direct specialization to the standard mathlib models of both localizations. -/
theorem atPrime_factors (n : ℕ) :
    HasFactors (p : Localization.AtPrime Q)
      (Character.extra (Localization.AtPrime Q) (PrimeLine.s p) m)
      (LocalizedModule Q.primeCompl (GroupH (ρ.tprod τ) (n+1))) :=
  localized_model Q hQ ρ b hc σ f move h n (LocalizedModule.mkLinearMap Q.primeCompl _)

end
end CommutingLifts.LieVertices.ChartTransfer
