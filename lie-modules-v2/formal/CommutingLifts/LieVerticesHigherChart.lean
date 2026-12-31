module

public import CommutingLifts.LieVerticesHigherSupport

/-!
# Localized coefficient input, with the tensor product and actual orbit stabilizers
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]

open MulAction TensorProduct

/-- Local input for the torsion theorem. The comparison f identifies
the coefficient module localized at D with a tensor product. All the
remaining data are at the level of group actions, not cohomology. -/
inductive Chart (D : Submonoid R) (ρ : Rep R G A) (p m : ℕ) : Prop
  | tensor {S U V B : Type} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
      [IsLocalRing S] [Algebra R S] [AddCommGroup U] [Module S U]
      [AddCommGroup V] [Module S V] [Module R (U ⊗[S] V)] [IsScalarTower R S (U ⊗[S] V)]
      [CommGroup B] [Fintype B] (s : B) (hs : Generates s)
      (eqp : Fintype.card B = p) (hr : (p : S) ≠ 0)
      (σ : Rep S G U) (τ : Rep S G V) (f : A →ₗ[R] (U ⊗[S] V))
      (loc : IsLocalizedModule D f) (move : ∀ g x, f (ρ g x) = σ.tprod τ g (f x))
      (T : Subgroup G) (hi : IsUnit (T.index : S)) {X : Type} [Fintype X] [MulAction T X]
      (b : Monomial (Norms.sub τ T) X) (hc : ∀ g x, (b.c g x)^m = 1)
      (h : ∀ x : X, ByRestriction B (Norms.sub (Norms.sub σ T) (stabilizer T x))) :
      Chart D ρ p m

theorem Chart.killed [Fintype G] {D : Submonoid R} {ρ : Rep R G A} {p m : ℕ}
    (a : Chart D ρ p m) (hp : p.Prime) (n : ℕ) (x : GroupH ρ (n+1)) :
    ∃ d : D, d.val • p • x = 0 := by
  cases a with
  | tensor s hs eqp hr σ τ f loc move T hi b hc h =>
    subst p
    refine Localize.local_kill D ρ (σ.tprod τ) f move (n+1) _ (fun y => ?_) x
    have he := local_killed σ τ T hi b s hs hr hp m hc h n y
    rwa [Nat.cast_smul_eq_nsmul] at he

end
end CommutingLifts.LieVertices.Higher
