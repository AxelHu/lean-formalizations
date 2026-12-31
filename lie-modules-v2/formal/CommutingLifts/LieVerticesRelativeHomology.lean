module
public import CommutingLifts.LieVerticesRelativeAffineSize
public import CommutingLifts.LieVerticesRelativeFlagTransport
public import CommutingLifts.LieVerticesRelativeExtensionMap

/-!
# Integral affine cycles realize the author's full translation representation over every field
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module OrderDual Geometry Primal

namespace Affine

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {G V : Type} [Group G]
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]


open Flags
open scoped Flags.Flat

variable (K : Type) [Field K]

/-- Send a descending chamber to its bounded affine flag. The discarded
endpoints are restored, and no coefficient is changed. All image classes
are cycles, and injectivity follows because no longer flag exists.
The matched dimension theorem gives surjectivity. -/
def homology (s : Flags.Flat.Shift G V) : M p K V ≃ₗ[K] H p K V :=
  LinearEquiv.ofInjectiveOfFinrankEq ((view (ZMod p) V).toClass K)
    ((view (ZMod p) V).class_injective K Flags.Flat.increasing (flag_degree p V))
    (matching_rank p K s)

theorem homology_action (s : Flags.Flat.Shift G V) (g : G) (f : M p K V) :
    s.homology (p := p) K g (homology p K s f) = homology p K s (rep p K s g f) := by
  let := s.symmetry (ZMod p)
  exact (view (ZMod p) V).class_move ((moves p V).move (parameter p V (s.move g))) g
    (flat_translate p (s.move g)) (f := f) (g := rep p K s g f) (rep_at p K s g f)

end Affine

end
end CommutingLifts.LieVertices.Relative
