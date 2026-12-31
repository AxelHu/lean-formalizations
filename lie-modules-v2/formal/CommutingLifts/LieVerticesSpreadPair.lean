module
public import CommutingLifts.LieVerticesChartTransferDivisors
public import CommutingLifts.LieVerticesHigherGlobal

/-!
# Cohomology of tensor products over a Dedekind domain via a given local coefficient model.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher TensorProduct
namespace Spread

section
variable {R G A B : Type} [CommRing R] [Group G] [Fintype G] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (ρ : Rep R G A) (σ : Rep R G B)

abbrev atPoint (D : Submonoid R) := Chart D (ρ.tprod σ)
abbrev atAll := Charts (ρ.tprod σ)
abbrev cohomology := GroupH (ρ.tprod σ)

end

variable {p m : ℕ} [Fact p.Prime] {T : Type} [Group T] [Fintype T]
    {R A M X S V : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    [Fintype X] [MulAction T X] (ρ : Rep R T A) {τ : Rep R T M}
    (b : Monomial τ X) (hc : ∀ g x, (b.c g x)^m = 1)
    (σ : Rep S T V) (Q : Ideal R) [Q.IsPrime] [IsLocalization.AtPrime S Q]
    (hq : (p : R) ∈ Q)
    (f : A →ₗ[R] V) [IsLocalizedModule Q.primeCompl f]
    (hm : ∀ g x, f (ρ g x) = σ g (f x))
    (h : ∀ {J : Type} [Group J] [Fintype J] (i : J →* T),
      Function.Injective i → IsPGroup p J → ByRestriction (PrimeLine.B p) (σ.comp i))

include b hc hq hm h in
theorem atPoint_of : atPoint ρ τ Q.primeCompl p m :=
  ChartTransfer.chart Q hq ρ b hc σ f hm h

omit [IsDedekindDomain R] [CharZero R] in
theorem positive [Module.Finite ℤ R] [Module.Finite R A]
    (h : atAll ρ τ m) (s : ℕ) (b : Monomial τ X) :
    Finite (cohomology ρ τ (s+1)) ∧
      Squarefree (AddMonoid.exponent (cohomology ρ τ (s+1))) := by
  let _ : Module.Finite R (A ⊗[R] M) := Module.Finite.equiv (b.coords A).symm
  let _ : Module.Finite ℤ (A ⊗[R] M) := Module.Finite.trans R _
  exact Higher.torsion (ρ.tprod τ) m h s

end Spread

end LieVertices

end
end CommutingLifts
