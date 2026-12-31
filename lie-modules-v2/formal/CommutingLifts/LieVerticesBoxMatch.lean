module
public import CommutingLifts.LieVerticesBoxOrbits

/-!
# Match the affine and partition degrees simultaneously for all translation subgroups
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Flags.Flat.Shift
open Symmetry
open scoped Boolean Partition
variable {G X V : Type} [Group G] [Fintype G] [MulAction G X] [Fintype X]
  (K : Type) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  [AddCommGroup V] [Module (ZMod p) V] [Finite V] (s : Shift G V)
  (reg : Function.Bijective s.move) (gp : IsPGroup p G)
  (x : X) (free : ∀ (g : G) (y : X), g • y = y → g = 1)

abbrev adjusted (X : Type) [Fintype X] [MulAction G X] :=
  letI := s.symmetry (ZMod p)
  ((down G (AffineSubspace (ZMod p) V) K).prod (up G (Set X) K)).adjust
    (-(height p G : ℤ))

include reg gp x free in
theorem matching_degrees :
    letI := s.symmetry (ZMod p)
    ∀ Q : Subgroup G, ∃ n, (up G (Setoid X) K).At Q n ∧ (s.adjusted (p := p) K X).At Q n := by
  let := s.symmetry (ZMod p)
  intro Q
  have gq := gp.to_subgroup Q
  refine ⟨_,Partition.orbits K gq x free,?_⟩
  have h := Box.System.at_prod _ _ gq (chains_at K gq s reg) (Boolean.orbits (X := X) K gq)
  have ht := Box.System.at_adjust Q _ h (-(height p G : ℤ))
  have he : (height p G : ℤ) - height p Q + 1 +
      -(Fintype.card (Partition.Index Q X) : ℤ) + -(height p G : ℤ) =
      -((Fintype.card (Partition.Index Q X) : ℤ) - 1 + Nat.log p (Nat.card Q)) := by
    unfold height
    omega
  rw [he] at ht
  exact ht

include reg gp in
theorem without_line (X : Type) [Fintype X] [MulAction G X] :
    letI := s.symmetry (ZMod p)
    Nonempty ((s.homology (p := p) K).asModule ≃ₗ[MonoidAlgebra K G]
      (s.adjusted (p := p) K X).space) := by
  let := s.symmetry (ZMod p)
  have e := Box.System.with_line (down G (AffineSubspace (ZMod p) V) K)
    (up G (Set X) K) gp (chains_at K (gp.to_subgroup ⊥) s reg)
    (Boolean.orbits (X := X) K (gp.to_subgroup ⊥)) (Boolean.line (X := X) K)
  exact e

end Flags.Flat.Shift

end LieVertices

end
end CommutingLifts
