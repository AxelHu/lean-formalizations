module
public import CommutingLifts.LieVerticesAdjustExponent

/-!
# Cohomology with arbitrary monomial unit coefficients on the actual section.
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

open AdjustLines

include b hn in
theorem all_units [Module.Finite ℤ R] (s : ℕ) :
    Finite (cohomology (A := ↥(fixedSpace R φ)) (quotientLie R φ hφ) τ (s + 1)) ∧
    Squarefree (AddMonoid.exponent
      (cohomology (A := ↥(fixedSpace R φ)) (quotientLie R φ hφ) τ (s + 1))) :=
  tensor_positive φ hφ (normalized b) (finite_exponent b) hn s

include b hn in
theorem character_divisors
    (hm : ∀ x, ∀ z : MulAction.stabilizer T x, (b.character x z)^m = 1)
    (Q : Ideal R) [Q.IsPrime] (hq : (p : R) ∈ Q) (s : ℕ) :
    divisors (A := ↥(fixedSpace R φ)) (quotientLie R φ hφ) (τ := τ)
      (Localization.AtPrime Q) p m s :=
  at_prime φ hφ (normalized b) (AdjustLines.exponent b hm) hn Q hq s

end Spread

end LieVertices

end
end CommutingLifts
