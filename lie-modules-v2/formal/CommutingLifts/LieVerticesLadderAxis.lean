module
public import CommutingLifts.LieVerticesRelativeBridge
public import CommutingLifts.LieVerticesHigherAffineSequence

/-!
# Splitting off a translation line without a choice of basis on the quotient.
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


def standard (V : Type) [AddCommGroup V] : Shift (Multiplicative V) V :=
  ⟨Multiplicative.toAdd,fun _ _ => rfl⟩

structure Axis (U : Submodule (ZMod p) V) where
  H : Submodule (ZMod p) V
  split : IsCompl U H
  vertical : ZMod p ≃ₗ[ZMod p] U

namespace Axis
variable {U : Submodule (ZMod p) V} (a : Axis U)

theorem exists_axis (U : Submodule (ZMod p) V) (hu : finrank (ZMod p) U = 1) :
    Nonempty (Axis U) := by
  obtain ⟨H,h⟩ := U.exists_isCompl
  let := Module.finite_of_finrank_pos (show 0 < finrank (ZMod p) U by omega)
  exact ⟨H,h,LinearEquiv.ofFinrankEq _ _ (by rw [hu,Module.finrank_self])⟩

abbrev W (U : Submodule (ZMod p) V) := Multiplicative (V ⧸ U)

def sectionMap : (V ⧸ U) ≃ₗ[ZMod p] a.H := U.quotientEquivOfIsCompl _ a.split

def join : ((V ⧸ U) × ZMod p) ≃ V :=
  (a.sectionMap.toEquiv.prodCongr a.vertical.toEquiv).trans
    (Submodule.prodEquivOfIsCompl _ _ a.split.symm).toEquiv

def shift : Shift (W U × B p) V where
  move g := (a.sectionMap g.1.toAdd).val + (a.vertical g.2.toAdd).val
  add x y := by
    change (a.sectionMap (x.1.toAdd + y.1.toAdd)).val +
        (a.vertical (x.2.toAdd + y.2.toAdd)).val =
      ((a.sectionMap x.1.toAdd).val + (a.vertical x.2.toAdd).val) +
        ((a.sectionMap y.1.toAdd).val + (a.vertical y.2.toAdd).val)
    rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add]
    abel

theorem regular : Function.Bijective a.shift.move :=
  ((Equiv.prodCongr Multiplicative.toAdd Multiplicative.toAdd).trans a.join).bijective

theorem push (g : W U × B p) : U.mkQ (a.shift.move g) = g.1.toAdd := by
  change U.mkQ ((a.sectionMap g.1.toAdd).val + (a.vertical g.2.toAdd).val) = _
  rw [map_add,show U.mkQ (a.vertical g.2.toAdd).val = 0 from
    LinearMap.mem_ker.mp ((Submodule.ker_mkQ U).symm ▸ (a.vertical g.2.toAdd).property :
      (a.vertical g.2.toAdd).val ∈ LinearMap.ker U.mkQ),add_zero]
  exact Submodule.mk_quotientEquivOfIsCompl_apply a.split _

end Axis
end Recurring

end LieVertices

end
end CommutingLifts
