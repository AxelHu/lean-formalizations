module
public import CommutingLifts.LieVerticesBundleLocal
public import CommutingLifts.LieVerticesBundleFunctions
public import CommutingLifts.LieVerticesGreenCells

/-!
# Fixed induced cells are indexed by the Weyl group and the fully fixed fibre.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Matrix
namespace Green
namespace Cells

variable {G X K : Type} [Group G] {P : Subgroup G} [MulAction P X]
open Bundle

local notation "T₀" => (⊤ : Subgroup P)
local notation "F" => fixedPoints (⊤ : Subgroup P) X
local notation "Z" => fixedPoints P (Cell P X)

theorem stays (x : F) (g : P) : g • x.val = x.val :=
  x.property (⟨g,Subgroup.mem_top g⟩ : T₀)

variable [Fintype G]

def denote (w : Weyl P) (x : F) : Z :=
  ⟨⟨((fixedEquiv P).symm w).val,x.val⟩,fun g =>
    congrArg₂ Cell.mk
      (((fixedEquiv P).symm w).property g :
        g.val • ((fixedEquiv P).symm w).val = ((fixedEquiv P).symm w).val)
      (stays x (twist g.val _))⟩

def recorded (v : Z) : F := by
  refine ⟨v.val.label,?_⟩
  intro p
  obtain ⟨u,hu⟩ := Finite.injective_iff_surjective.mp (change_injective (index v)) p.val
  change p.val • v.val.label = v.val.label
  rw [← hu]
  exact congrArg Cell.label (v.property u)

def marks : (Σ _ : Weyl P, F) ≃ Z where
  toFun v := denote v.1 v.2
  invFun v := ⟨fixedEquiv P (index v), recorded v⟩
  left_inv := by
    rintro ⟨w,x⟩
    change Sigma.mk (β := fun _ : Weyl P => F) (fixedEquiv P ((fixedEquiv P).symm w))
      x = ⟨w,x⟩
    rw [(fixedEquiv P).apply_symm_apply]
  right_inv v := by
    apply Subtype.ext
    change Cell.mk ((fixedEquiv P).symm (fixedEquiv P (index v))).val v.val.label = v.val
    rw [(fixedEquiv P).symm_apply_apply]
    rfl

theorem slot_mk (g : NormGroup P) : ((fixedEquiv P).symm (toWeyl P g)).val =
    (g.val : G ⧸ P) := by
  let i : FixedCosets P :=
    ⟨g.val,Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer.mpr g.property⟩
  have h : fixedEquiv P i = toWeyl P g :=
    QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (QuotientGroup.eq.mp
      (rep_mk (g.val : G ⧸ P))))
  rw [← h,(fixedEquiv P).symm_apply_apply]

theorem denote_val (g : NormGroup P) (x : F) :
    (denote (toWeyl P g) x).val = position P g.val x.val := by
  change Cell.mk ((fixedEquiv P).symm (toWeyl P g)).val x.val =
    Cell.mk (g.val : G ⧸ P) ((offset P g.val)⁻¹ • x.val)
  rw [slot_mk,stays]

theorem denote_left (g : NormGroup P) (w : Weyl P) (x : F) :
    localPerm _ g (denote w x) = denote (toWeyl P g * w) x := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective w
  apply Subtype.ext
  change g.val • (denote (toWeyl P v) x).val =
    (denote (toWeyl P g * toWeyl P v) x).val
  rw [← map_mul,denote_val,denote_val,Subgroup.coe_mul,position_left]

end Cells
end Green

end LieVertices

end
end CommutingLifts
