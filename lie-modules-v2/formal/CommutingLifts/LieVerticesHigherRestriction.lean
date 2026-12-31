module

public import CommutingLifts.LieVerticesHigherProducts

/-!
# The cohomology of a sum of induced modules, with multiplicities
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G I A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {P : I → Subgroup G}

open Norms

/-- Restriction data of the form in (restriction). The first index i runs
over representatives and the second over the m(i) copies of this summand. -/
abbrev InducedCopies (ρ : Rep R G A) (σ : ∀ i, Rep R (P i) (N i)) (m : I → ℕ) :=
  Components ρ (fun j : (i : I) × Fin (m i) => act (σ j.1))

namespace InducedCopies

variable {ρ : Rep R G A} {σ : ∀ i, Rep R (P i) (N i)} {m : I → ℕ}
    (D : InducedCopies ρ σ m)

def iso (n : ℕ) : GroupH ρ n ≃ₗ[R]
    ((j : (i : I) × Fin (m i)) → GroupH (σ j.1) n) :=
  (Components.iso D n).trans (LinearEquiv.piCongrRight fun j => Shapiro.iso n (σ j.1))

include D in
theorem annihilate (n : ℕ) (r : R)
    (h : ∀ i, ∀ x : GroupH (σ i) n, r • x = 0) (x : GroupH ρ n) : r • x = 0 := by
  apply (iso D n).injective
  rw [map_smul,map_zero]
  exact funext fun j => h j.1 _

end InducedCopies

end
end CommutingLifts.LieVertices.Higher
