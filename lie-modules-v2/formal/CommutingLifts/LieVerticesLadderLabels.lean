module
public import CommutingLifts.LieVerticesLadderAxis

/-!
# Inverse coset coordinates and the graphs of all complements of the axis.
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


namespace Axis
variable {U : Submodule (ZMod p) V} (a : Axis U)

abbrev Planes (U : Submodule (ZMod p) V) :=
  {H : Submodule (ZMod p) V // IsCompl U H}

def residue (H : Planes U) : ZMod p ≃ₗ[ZMod p] V ⧸ H.val :=
  a.vertical.trans (H.val.quotientEquivOfIsCompl U H.property.symm).symm

def graph (H : Planes U) : W U →* B p where
  toFun g := Multiplicative.ofAdd (-(a.residue H).symm (H.val.mkQ (a.sectionMap g.toAdd).val))
  map_one' := by
    change Multiplicative.ofAdd (-(a.residue H).symm (H.val.mkQ (a.sectionMap 0).val)) = _
    simp
  map_mul' x y := by
    change Multiplicative.ofAdd (-(a.residue H).symm
      (H.val.mkQ (a.sectionMap (x.toAdd + y.toAdd)).val)) = _
    rw [map_add,Submodule.coe_add,map_add,map_add,neg_add]
    rfl

def address (H : Planes U) : B p ≃ V ⧸ H.val :=
  (Multiplicative.toAdd.trans (Equiv.neg _)).trans (a.residue H).toEquiv

theorem residue_apply (H : Planes U) (x : ZMod p) :
    a.residue H x = H.val.mkQ (a.vertical x).val := rfl

theorem transport (H : Planes U) (b : B p) (g : W U × B p) :
    a.address H (b * Line.label (a.graph H) g) =
      a.address H b + H.val.mkQ (a.shift.move g⁻¹) := by
  rw [a.shift.inv]
  change a.residue H (-(b.toAdd + (g.2.toAdd + -(-(a.residue H).symm
    (H.val.mkQ (a.sectionMap g.1.toAdd).val))))) = a.residue H (-b.toAdd) +
    H.val.mkQ (-((a.sectionMap g.1.toAdd).val + (a.vertical g.2.toAdd).val))
  rw [neg_neg,map_neg,map_add,map_add,LinearEquiv.apply_symm_apply,map_neg,map_neg,map_add,
    a.residue_apply H g.2.toAdd]
  abel

end Axis
end Recurring

end LieVertices

end
end CommutingLifts
