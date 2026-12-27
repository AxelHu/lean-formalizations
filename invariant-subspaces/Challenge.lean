module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The one-sided quadratic bound for an invariant family

The directed distance from A to B is the dimension of the image of A
in V / B. Over any field, assume all ordered pairs of members of a
nonempty group-stable family have directed distance at most k. There
is an invariant H whose distances to the members are at most k, while
the distances back are at most k squared. Neither the group, the
family nor the ambient dimension is assumed finite.

Finite-dimensionality of every quotient image is part of the claim.
Without it Lean's natural-valued finrank can also be zero on an
infinite-dimensional space.
-/

public section
namespace InvariantFamily

/-- Main bound of "The quadratic one-sided bound for arbitrary invariant
families of subspaces". Only closure under the group is assumed. -/
theorem quadratic_bound
    {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) (F : Set (Submodule K V))
    (nonempty : F.Nonempty)
    (stable : ∀ g A, A ∈ F → A.map (ρ g).toLinearMap ∈ F)
    (k : ℕ)
    (finite : ∀ A ∈ F, ∀ B ∈ F, FiniteDimensional K (A.map B.mkQ))
    (bound : ∀ A ∈ F, ∀ B ∈ F, Module.finrank K (A.map B.mkQ) ≤ k) :
    ∃ H : Submodule K V,
      (∀ g, H.map (ρ g).toLinearMap = H) ∧
      ∀ A ∈ F,
        FiniteDimensional K (H.map A.mkQ) ∧
        FiniteDimensional K (A.map H.mkQ) ∧
        Module.finrank K (H.map A.mkQ) ≤ k ∧
        Module.finrank K (A.map H.mkQ) ≤ k ^ 2 := by
  sorry

end InvariantFamily
