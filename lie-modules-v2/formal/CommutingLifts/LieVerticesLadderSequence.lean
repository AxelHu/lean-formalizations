module
public import CommutingLifts.LieVerticesLadderStart

/-!
# The actual affine line sequence is the complement-graph recursion, with the same augmentation.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Higher.PrimeLine
open Flags.Flat
open scoped Flags.Flat.Shift
namespace Recurring

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]


variable [Finite V] (R : Type) [CommRing R]
open Relative
namespace Axis

variable {U : Submodule (ZMod p) V} (a : Axis U) {I : Type} [Fintype I]
    (e : Option I ≃ Planes U)

theorem on_quotient (g : W U × B p) :
    Affine.rep p R (Affine.pushShift p a.shift U.mkQ) g =
    Affine.rep p R (standard (V ⧸ U)) g.1 := by
  rw [Affine.translation_rep,Affine.translation_rep]
  change (Affine.translation p R (U.mkQ (a.shift.move g⁻¹))).toLinearMap = _
  rw [a.push]
  rfl

def sequence (hu : finrank (ZMod p) U = 1) : Line.Sequence (fun i => a.graph (e i))
    (Affine.rep p R (standard (V ⧸ U))) (Affine.rep p R a.shift) where
  i := (a.distribute e R _).toLinearMap.comp (Affine.line p R U hu)
  injective := (a.distribute e R _).injective.comp (Affine.line_injective p R U hu)
  equivariant g x := by
    funext i b
    change Affine.line p R U hu (Affine.rep p R a.shift g x) ⟨e i, a.address (e i) b⟩ =
      Affine.rep p R (standard (V ⧸ U)) g.1
        (Affine.line p R U hu x ⟨e i, a.address (e i) (b * Line.label (a.graph (e i)) g)⟩)
    rw [Affine.line_action,a.transport,a.on_quotient R g]
  exact y := by
    let := Affine.labelIndex p U
    obtain ⟨z,rfl⟩ := (a.distribute e R _).surjective y
    rw [a.distribute_sum,Affine.line_kernel p R U hu]
    exact exists_congr fun x => (a.distribute e R _).injective.eq_iff.symm

end Axis
end Recurring

end LieVertices

end
end CommutingLifts
