module

public import CommutingLifts.LieVerticesChartTransferPrime

/-!
# Tensor coefficient charts from ordinary p-subgroup restrictions
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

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
/-- Direct local chart. Only the first representation is supplied in localized
form. Ordinary decompositions are required only for its p-subgroup restrictions. -/
theorem chart : Chart Q.primeCompl (ρ.tprod τ) p m := by
  let _ := IsLocalization.isDomain_of_le_nonZeroDivisors S Q.primeCompl_le_nonZeroDivisors
  let _ := atPrime_dvr S Q hQ
  exact chart_local Q.primeCompl (prime_nonunit S Q hQ) (prime_nonzero S Q)
    ρ b hc σ f move h

include hQ hc move h in
theorem chart_killed (n : ℕ) (x : GroupH (ρ.tprod τ) (n+1)) :
    ∃ d : Q.primeCompl, d.val • p • x = 0 :=
  (chart Q hQ ρ b hc σ f move h).killed Fact.out n x

end
end CommutingLifts.LieVertices.ChartTransfer
