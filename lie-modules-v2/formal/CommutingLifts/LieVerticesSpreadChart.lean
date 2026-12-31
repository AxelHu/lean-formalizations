module
public import CommutingLifts.LieVerticesSpreadQuotient
public import CommutingLifts.LieVerticesSpreadPair
public import CommutingLifts.LieVerticesHigherGlobal

/-!
# A monomial coefficient on any section of the Lie lattice satisfies the local hypotheses.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Norms IndFixed Deflation Higher TensorProduct
namespace Spread

variable {n p m : ℕ} [Fact p.Prime] {T : Type} [Group T] [Fintype T] {H : Subgroup (Sn n)}
    (φ : H →* T) (hφ : Function.Surjective φ)
    {R M X : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [AddCommGroup M] [Module R M]
    [Fintype X] [MulAction T X] {τ : Rep R T M} (b : Monomial τ X)
    (hc : ∀ g x, (b.c g x)^m = 1) (hn : 1 ≤ n)

include hc hn in
set_option maxHeartbeats 72000 in
theorem chart_over (S : Type) [CommRing S] [IsDomain S] [CharZero S] [Algebra R S]
    [IsLocalRing S] (Q : Ideal R) [Q.IsPrime] [IsLocalization.AtPrime S Q] (hq : (p : R) ∈ Q) :
    atPoint (A := ↥(fixedSpace R φ)) (quotientLie R φ hφ) τ Q.primeCompl p m := by
  obtain ⟨f,hf,hm,_⟩ := between_localized φ hφ R S Q.primeCompl hn
  have Z := @atPoint_of p m _ T _ _ R ↥(fixedSpace R φ) M X S ↥(fixedSpace S φ)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (quotientLie R φ hφ) τ b hc (quotientLie S φ hφ) Q _ _ hq f hf hm
  apply Z
  intro J _ _ i hi hj
  exact for_chart φ hφ i hi S (ChartTransfer.prime_nonunit S Q hq) hn hj

include hc hn in
theorem charts : atAll (A := ↥(fixedSpace R φ)) (quotientLie R φ hφ) τ m := by
  intro q hq _ Q _ h
  let := Fact.mk hq
  let _ : CharZero (Localization.AtPrime Q) := charZero_of_injective_algebraMap
    (IsLocalization.injective (Localization.AtPrime Q) Q.primeCompl_le_nonZeroDivisors)
  exact chart_over φ hφ b hc hn (Localization.AtPrime Q) Q h

end Spread

end LieVertices

end
end CommutingLifts
