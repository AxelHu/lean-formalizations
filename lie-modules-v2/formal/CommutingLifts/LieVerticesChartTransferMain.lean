module

public import CommutingLifts.LieVerticesChartTransferChart

/-!
# Elementary divisors over the actual localized coefficient ring
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

variable {R S G M U X : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [Fintype G] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module S U] [Fintype X] [MulAction G X]
    {p m : ℕ} [Fact p.Prime] [IsDedekindDomain R] [CharZero R]
    (Q : Ideal R) [Q.IsPrime] [IsLocalization.AtPrime S Q] (hQ : (p : R) ∈ Q)
    {τ : Rep R G M} (b : Monomial τ X) (hc : ∀ g x, (b.c g x)^m = 1)
    (σ : Rep S G U)
    (h : ∀ {J : Type} [Group J] [Fintype J] (i : J →* G),
      Function.Injective i → IsPGroup p J → ByRestriction (PrimeLine.B p) (σ.comp i))

include hQ hc h in
/-- Actual elementary divisor alternatives over the localization. The local
computation only needs σ, with no choice of an integral model for σ. -/
theorem local_torsion (n : ℕ) :
    HasFactors (p : S) (Character.extra S (PrimeLine.s p) m)
      (GroupH (σ.tprod (CycleCount.baseRep S τ)) (n+1)) := by
  let _ := IsLocalization.isDomain_of_le_nonZeroDivisors S Q.primeCompl_le_nonZeroDivisors
  let _ := atPrime_dvr S Q hQ
  exact factors (prime_nonunit S Q hQ) (prime_nonzero S Q)
    σ (CycleCount.base b S) (base_power b S hc) h n

include hQ hc h in
theorem local_killed (n : ℕ) (x : GroupH (σ.tprod (CycleCount.baseRep S τ)) (n+1)) :
    (p : S) • x = 0 := by
  let _ := IsLocalization.isDomain_of_le_nonZeroDivisors S Q.primeCompl_le_nonZeroDivisors
  let _ := atPrime_dvr S Q hQ
  exact killed (prime_nonunit S Q hQ) (prime_nonzero S Q)
    σ (CycleCount.base b S) (base_power b S hc) h n x

end
end CommutingLifts.LieVertices.ChartTransfer
