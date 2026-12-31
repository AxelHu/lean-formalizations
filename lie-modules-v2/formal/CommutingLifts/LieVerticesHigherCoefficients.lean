module

public import CommutingLifts.LieVerticesHigherUniversalExact

/-!
# Universal coefficients for the actual coinduced resolution
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

abbrev KilledSub (p : R) (A : Type) [AddCommGroup A] [Module R A] :=
  LinearMap.ker (p • (LinearMap.id : A →ₗ[R] A))

def killedSubIso (p : R) (h : ∀ x : A, p • x = 0) :
    KilledSub p A ≃ₗ[R] A :=
  LinearEquiv.ofBijective (KilledSub p A).subtype
    ⟨Subtype.val_injective,fun x => ⟨⟨x,h x⟩,rfl⟩⟩

def killedQuotIso (p : R) (h : ∀ x : A, p • x = 0) :
    Reduction p A ≃ₗ[R] A :=
  (LinearEquiv.ofBijective (quotientMap p (A := A))
    ⟨(injective_iff_map_eq_zero _).mpr (by
      intro x hx
      obtain ⟨y,hy⟩ := (Adjacent.red_zero p (box R A) x).mp hx
      exact hy.symm.trans (h y)),quotient_onto _⟩).symm

variable [IsDomain R] [IsPrincipalIdealRing R] [Finite G] [Free R A] [Module.Finite R A]
    (p : R) (ρ : Rep R G A)

theorem projective_boundaries (n : ℕ) :
    Projective R ((Standard.model R G).adjacent ρ n).b.range := by
  change Projective R (Standard.diff R G (n+1) ρ).range
  infer_instance

/-- This is a splitting of R-modules obtained by choosing a section onto
the free boundary module. The splitting is not asserted to be natural. -/
def uct (hp : IsSMulRegular A p) (n : ℕ) :
    GroupH (reduced p ρ) n ≃ₗ[R] Reduction p (GroupH ρ n) × KilledSub p (GroupH ρ (n+1)) := by
  let := projective_boundaries ρ n
  exact (integralPair (Standard.model R G) p ρ hp n).symm.trans
    (UCT.decompose ((Standard.model R G).adjacent ρ n) p)

def uctKilled (hp : IsSMulRegular A p) (n : ℕ)
    (hn : ∀ x : GroupH ρ n, p • x = 0) (hs : ∀ x : GroupH ρ (n+1), p • x = 0) :
    GroupH (reduced p ρ) n ≃ₗ[R] GroupH ρ n × GroupH ρ (n+1) :=
  (uct p ρ hp n).trans (LinearEquiv.prodCongr (killedQuotIso p hn) (killedSubIso p hs))

end
end CommutingLifts.LieVertices.Higher
