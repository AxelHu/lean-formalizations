module
public import CommutingLifts.LieVerticesSpreadPair

/-!
# The two possible types of local elementary summands, with the case of the prime two combined.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher TensorProduct
namespace Spread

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


def Divisors (S : Type) [CommRing S] (p m : ℕ) (W : Type)
    [AddCommGroup W] [Module S W] : Prop :=
  (∃ d : ℕ, Nonempty (W ≃ₗ[S] (Fin d → S ⧸ Ideal.span {(p : S)}))) ∨
    (p ∣ m ∧ p ≠ 2 ∧ ∃ u : Sˣ, orderOf u = p ∧ ∃ d e : ℕ, 0 < e ∧
      Nonempty (W ≃ₗ[S] (Fin d → S ⧸ Ideal.span {(p : S)}) ×
        (Fin e → S ⧸ Ideal.span {1 - (u : S)})))

omit [IsDedekindDomain R] [CharZero R] in
def divisors (S : Type) [CommRing S] [Algebra R S] (p m s : ℕ) : Prop :=
  Divisors S p m (S ⊗[R] cohomology ρ τ (s+1))

include b hc hq hm h in
theorem divisors_of (s : ℕ) : divisors ρ (τ := τ) S p m s :=
  ChartTransfer.elementary_divisors Q hq ρ b hc σ f hm h s

end Spread

end LieVertices

end
end CommutingLifts
