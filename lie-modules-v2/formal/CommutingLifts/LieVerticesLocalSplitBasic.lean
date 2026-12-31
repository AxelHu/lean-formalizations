module

public import CommutingLifts.LieVerticesMapInduceBaseCopies

/-!
# The local alternative and equivariant decompositions of a projection
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

variable {R G A B : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {ρ : Representation R G A} {τ : Representation R G B}

/-- The two alternatives needed for exchange. This also permits a zero summand. -/
def Local (ρ : Representation R G A) : Prop :=
  ∀ u : A →ₗ[R] A, u ∈ MapLift.hom ρ ρ →
    Function.Bijective u ∨ Function.Bijective ((LinearMap.id : A →ₗ[R] A) - u)

theorem inv_move (e : A ≃ₗ[R] B) (h : e.toLinearMap ∈ MapLift.hom ρ τ) :
    e.symm.toLinearMap ∈ MapLift.hom τ ρ := by
  intro t x
  apply e.injective
  change e (e.symm (τ t x)) = e (ρ t (e.symm x))
  rw [e.apply_symm_apply]
  exact ((h t _).trans (congrArg (τ t) (e.apply_symm_apply x))).symm

variable {I : Type} {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- Write a projection as a sum of rank blocks via the indicated family.
The two support identities avoid any choice of complements during elimination. -/
structure Expansion (τ : Representation R G B) (σ : ∀ i, Representation R G (M i))
    (E : B →ₗ[R] B) (s : Finset I) where
  col : ∀ i, M i →ₗ[R] B
  row : ∀ i, B →ₗ[R] M i
  col_move : ∀ i, col i ∈ MapLift.hom (σ i) τ
  row_move : ∀ i, row i ∈ MapLift.hom τ (σ i)
  col_fix : ∀ i x, E (col i x) = col i x
  row_fix : ∀ i x, row i (E x) = row i x
  total : ∀ x, ∑ i ∈ s, col i (row i x) = E x

structure Diagonal (τ : Representation R G B) (σ : ∀ i, Representation R G (M i))
    (E : B →ₗ[R] B) (s : Finset I) extends Expansion τ σ E s where
  same : ∀ i ∈ s, ∀ x, row i (col i x) = x
  cross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, row i (col j x) = 0

end
end CommutingLifts.LieVertices.LocalSplit
