module
public import CommutingLifts.LieVerticesSpreadChart

/-!
# Positive cohomology of every symmetric-group section with a monomial coefficient has squarefree exponent.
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
theorem tensor_positive [Module.Finite ℤ R] (s : ℕ) :
    Finite (cohomology (A := ↥(fixedSpace R φ)) (quotientLie R φ hφ) τ (s + 1)) ∧
    Squarefree (AddMonoid.exponent
      (cohomology (A := ↥(fixedSpace R φ)) (quotientLie R φ hφ) τ (s + 1))) := by
  have e := @positive m T _ _ R ↥(fixedSpace R φ) M X _ _ _ _ _ _ _
    (quotientLie R φ hφ) τ _ _ (charts φ hφ b hc hn) s b
  exact e

end Spread

end LieVertices

end
end CommutingLifts
