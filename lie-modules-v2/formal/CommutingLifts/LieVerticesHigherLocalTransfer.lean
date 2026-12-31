module

public import CommutingLifts.LieVerticesHigherExchange

/-!
# Local elementary divisors pass through subgroups of invertible index
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R M U V N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N]

theorem stable_blocks [IsLocalRing R] (p q : R) (a b : ℕ) :
    StableFactors p q (Powers.Blocks p q a b) := by
  have h : StableFactors p q (Empty → R) := StableFactors.empty
  have k : StableFactors p q (Fin b → Reduction q R) :=
    StableFactors.ofEquiv (h.prependMany HasFactors.second (local_cyclic q) b)
      LinearEquiv.prodUnique.symm
  exact k.prependMany HasFactors.first (local_cyclic p) a

/-- No appeal to uniqueness of a Smith decomposition. This works for
any two elements over a local ring, including associated elements. -/
theorem HasFactors.retract [IsLocalRing R] {p q : R} (h : HasFactors p q N)
    (a : Retract R M N) : HasFactors p q M := by
  obtain ⟨i,j,⟨e⟩⟩ := h
  exact stable_blocks p q i j _ (a.transport e)

theorem local_transfer [IsLocalRing R] {G : Type} [Group G] [Fintype G]
    (ρ : Rep R G M) (P : Subgroup G) (hi : IsUnit (P.index : R))
    {p q : R} (n : ℕ) (h : HasFactors p q (GroupH (Norms.sub ρ P) n)) :
    HasFactors p q (GroupH ρ n) :=
  h.retract (Transfer.retract ρ P hi n)

end
end CommutingLifts.LieVertices.Higher
