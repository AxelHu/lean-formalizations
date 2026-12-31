module

public import CommutingLifts.LieVerticesHigherFactors
public import CommutingLifts.LieVerticesHigherTensorIdentity

/-!
# Restriction followed by tensor identity and Shapiro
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

namespace Components

variable {ρ : Rep R G A} {σ : ∀ i, Rep R G (N i)} (D : Components ρ σ)

def twist (χ : G →* Rˣ) : Components (twistBy ρ χ) (fun i => twistBy (σ i) χ) where
  e := D.e
  move g x i := by
    rw [twist_apply,twist_apply,map_smul,Pi.smul_apply,D.move]

end Components

namespace InducedCopies

variable {ρ : Rep R G A} {σ : ∀ i, Rep R (P i) (N i)} {m : I → ℕ}
    (D : InducedCopies ρ σ m)

def twisted (χ : G →* Rˣ) (n : ℕ) :
    GroupH (twistBy ρ χ) n ≃ₗ[R] ((j : (i : I) × Fin (m i)) →
      GroupH (twistBy (σ j.1) (χ.comp (P j.1).subtype)) n) :=
  ((Components.twist D χ).iso n).trans
    (LinearEquiv.piCongrRight fun j => Shapiro.twisted (σ j.1) χ n)

include D in
theorem factors [Finite I] {p q : R} (χ : G →* Rˣ) (n : ℕ)
    (h : ∀ i, HasFactors p q (GroupH (twistBy (σ i) (χ.comp (P i).subtype)) n)) :
    HasFactors p q (GroupH (twistBy ρ χ) n) :=
  (HasFactors.family fun j : (i : I) × Fin (m i) => h j.1).ofEquiv (twisted D χ n)

end InducedCopies

end
end CommutingLifts.LieVertices.Higher
