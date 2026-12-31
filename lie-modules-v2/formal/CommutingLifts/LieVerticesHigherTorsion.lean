module

public import CommutingLifts.LieVerticesHigherMonomialTensor

/-!
# Local elementary divisors and exponent of the tensor product
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]
    {B : Type} [CommGroup B] [Fintype B] [IsDomain R] [IsPrincipalIdealRing R]

open MulAction

namespace Monomial

variable {X : Type} [Fintype X] [MulAction G X]
    (ρ : Rep R G A) {τ : Rep R G M} (b : Monomial τ X)
    (s : B) (hs : Generates s) (hr : (Fintype.card B : R) ≠ 0)
    (hp : (Fintype.card B).Prime) (m : ℕ)
    (hc : ∀ g x, (b.c g x)^m = 1)
    (h : ∀ x : X, ByRestriction B (Norms.sub ρ (stabilizer G x)))

include hs hr hp hc h in
theorem factors (n : ℕ) :
    HasFactors (Fintype.card B : R) (Character.extra R s m) (GroupH (ρ.tprod τ) (n+1)) :=
  (b.fibres ρ).factors _ fun x =>
    (h x).factors s hs hr hp m (b.character x) (fun u => hc u.val x) n

end Monomial

variable [Fintype G] [IsLocalRing R] (ρ : Rep R G A) (τ : Rep R G M)
    (T : Subgroup G) (hi : IsUnit (T.index : R))
    {X : Type} [Fintype X] [MulAction T X] (b : Monomial (Norms.sub τ T) X)
    (s : B) (hs : Generates s) (hr : (Fintype.card B : R) ≠ 0)
    (hp : (Fintype.card B).Prime) (m : ℕ) (hc : ∀ g x, (b.c g x)^m = 1)
    (h : ∀ x : X, ByRestriction B (Norms.sub (Norms.sub ρ T) (stabilizer T x)))

include hi hs hr hp hc h in
/-- The local torsion theorem. All representation decompositions required as
input are *ordinary*, before tensoring by the monomial representation. -/
theorem local_torsion (n : ℕ) :
    HasFactors (Fintype.card B : R) (Character.extra R s m) (GroupH (ρ.tprod τ) (n+1)) :=
  local_transfer (ρ.tprod τ) T hi (n+1)
    (b.factors (Norms.sub ρ T) s hs hr hp m hc h n)

include hi hs hr hp hc h in
theorem local_killed (n : ℕ) (x : GroupH (ρ.tprod τ) (n+1)) :
    (Fintype.card B : R) • x = 0 :=
  (local_torsion ρ τ T hi b s hs hr hp m hc h n).killed (Character.extra_dvd s m hs) x

end
end CommutingLifts.LieVertices.Higher
