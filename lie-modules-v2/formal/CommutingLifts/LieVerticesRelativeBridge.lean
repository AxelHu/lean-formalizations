module
public import CommutingLifts.LieVerticesRelativeHomology
public import CommutingLifts.LieVerticesRelativeEquivariant
public import CommutingLifts.LieVerticesIntegralAtPrime

/-!
# The actual affine flag lattice realizes the field and local systems.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith OrbitRank MapLift
open scoped Flags.Flat Flags.Symmetry
namespace Relative.Affine

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    {G V : Type} [Group G] [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (s : Flags.Flat.Shift G V)

theorem model :
    letI := s.symmetry (ZMod p)
    Affords (Flags.Symmetry.down G (AffineSubspace (ZMod p) V) K) (rep p K s) := by
  let := s.symmetry (ZMod p)
  exact ⟨homology p K s, homology_action p K s⟩

theorem change : Change (rep p ℤ s) (rep p K s) (reduce p K V) :=
  ⟨extension p K V,fun g x => (reduce_action p K s g x).symm⟩

theorem reduction_injective (R : Type) [CommRing R] [CharZero R] :
    Function.Injective (reduce p R V) := by
  intro x y h
  apply Subtype.ext
  funext a
  have he := congrFun (congrArg Subtype.val h) a
  rw [reduce_at,reduce_at] at he
  exact Int.cast_injective (α := R) he

theorem localized :
    IsLocalizedModule (primeIdeal p).primeCompl (reduce p (Zp p) V)  := by
  let := zp_charZero p
  exact LieLattice.at_prime p _ (reduction_injective p (Zp p)) (top_unique (spans p (Zp p) V))

end Relative.Affine

end LieVertices

end
end CommutingLifts
