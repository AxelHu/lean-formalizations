module
public import CommutingLifts.LieVerticesResidualIso
public import CommutingLifts.LieVerticesFlatSizes

/-!
# The residual action on the chains of affine subspaces
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Actual FlagAction Matrix MulAction
namespace Flags.Flat.Shift
open Symmetry

variable {G V : Type} [Group G] [AddCommGroup V] (s : Shift G V)
  [Finite V] (P : Subgroup G) {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
  (K : Type) [Field K] [CharP K p]

abbrev below :=
  (s.reduced P (ZMod p)).homology (p := p) K

variable {P : Subgroup G} (hp : IsPGroup p P)
theorem quotient_chains :
    Nonempty ((s.below P (p := p) K).asModule ≃ₗ[MonoidAlgebra K (Weyl P)]
      (s.localHomology K hp).asModule) := by
  let := s.symmetry (ZMod p)
  let := (s.reduced P (ZMod p)).symmetry (ZMod p)
  exact Symmetry.residual_module K hp (s.quotient (ZMod p) P)
    (fun g => s.diagram (ZMod p) P g.val)

end Flags.Flat.Shift

end LieVertices

end
end CommutingLifts
