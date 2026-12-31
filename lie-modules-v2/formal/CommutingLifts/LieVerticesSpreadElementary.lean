module
public import CommutingLifts.LieVerticesSpreadPositive
public import CommutingLifts.LieVerticesSpreadDivisors

/-!
# Elementary divisors in every positive degree on the localization of the original cohomology.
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
theorem tensor_divisors (S : Type) [CommRing S] [IsDomain S] [CharZero S] [Algebra R S]
    [IsLocalRing S] (Q : Ideal R) [Q.IsPrime] [IsLocalization.AtPrime S Q] (hq : (p : R) ∈ Q) (s : ℕ) :
    divisors (A := ↥(fixedSpace R φ)) (quotientLie R φ hφ) (τ := τ) S p m s := by
  obtain ⟨f,hf,hm,_⟩ := between_localized φ hφ R S Q.primeCompl hn
  have Z := @divisors_of p m _ T _ _ R ↥(fixedSpace R φ) M X S ↥(fixedSpace S φ)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (quotientLie R φ hφ) τ b hc (quotientLie S φ hφ) Q _ _ hq f hf hm
  refine Z ?_ s
  intro J _ _ i hi hj
  exact for_chart φ hφ i hi S (ChartTransfer.prime_nonunit S Q hq) hn hj

include hc hn in
theorem at_prime (Q : Ideal R) [Q.IsPrime] (hq : (p : R) ∈ Q) (s : ℕ) :
    divisors (A := ↥(fixedSpace R φ)) (quotientLie R φ hφ) (τ := τ)
      (Localization.AtPrime Q) p m s := by
  let _ : CharZero (Localization.AtPrime Q) := charZero_of_injective_algebraMap
    (IsLocalization.injective (Localization.AtPrime Q) Q.primeCompl_le_nonZeroDivisors)
  exact tensor_divisors φ hφ b hc hn (Localization.AtPrime Q) Q hq s

end Spread

end LieVertices

end
end CommutingLifts
