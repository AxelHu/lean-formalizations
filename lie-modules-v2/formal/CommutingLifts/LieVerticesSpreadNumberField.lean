module
public import CommutingLifts.LieVerticesSpreadElementary
public import CommutingLifts.LieVerticesCycloQuotIntegers

/-!
# The section theorem over the integer ring of a number field, including cyclotomic integer rings.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Deflation Higher NumberField
namespace Spread

variable {n p m : ℕ} [Fact p.Prime] {H : Subgroup (Sn n)} (N : Subgroup H) [N.Normal]
    {K M X : Type} [Field K] [NumberField K] [AddCommGroup M] [Module (𝓞 K) M]
    [Fintype X] [MulAction (H ⧸ N) X] {τ : Rep (𝓞 K) (H ⧸ N) M}
    (b : Monomial τ X) (hc : ∀ g x, (b.c g x)^m = 1) (hn : 1 ≤ n)

include hc hn in
theorem integers (s : ℕ) :
    Finite (cohomology (A := ↥(fixedSpace (𝓞 K) (QuotientGroup.mk' N)))
      (quotientLie (𝓞 K) (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) τ (s + 1)) ∧
    Squarefree (AddMonoid.exponent
      (cohomology (A := ↥(fixedSpace (𝓞 K) (QuotientGroup.mk' N)))
        (quotientLie (𝓞 K) (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) τ (s + 1))) :=
  tensor_positive (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) b hc hn s

include hc hn in
theorem integer_divisors (Q : Ideal (𝓞 K)) [Q.IsPrime] (hq : (p : 𝓞 K) ∈ Q) (s : ℕ) :
    divisors (A := ↥(fixedSpace (𝓞 K) (QuotientGroup.mk' N)))
      (quotientLie (𝓞 K) (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N))
      (τ := τ) (Localization.AtPrime Q) p m s :=
  at_prime (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) b hc hn Q hq s

end Spread

end LieVertices

end
end CommutingLifts
