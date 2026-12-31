module
public import CommutingLifts.LieVerticesGreenMarks
public import CommutingLifts.LieVerticesGreenCellTurn

/-!
# The right translation on fixed cells acts with the inverse right coset shift.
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

namespace Turn
variable {h : NormGroup P} (b : Turn h X)

def onFibre : Equiv.Perm F := b.τ.subtypePerm (p := fun x => x ∈ F) (by
  intro x
  constructor
  · intro hx p
    change p.val • x = x
    apply b.τ.injective
    rw [b.compat]
    exact hx (⟨_,Subgroup.mem_top (P.normalizerMonoidHom h p.val)⟩ : T₀)
  · intro hx p
    change p.val • b.τ x = b.τ x
    obtain ⟨u,hu⟩ := (P.normalizerMonoidHom h).surjective p.val
    rw [← hu,← b.compat,show u • x = x from hx (⟨u,Subgroup.mem_top u⟩ : T₀)])

variable [Fintype G] [Fintype X]

def onCells : Equiv.Perm Z := b.permute.subtypePerm (p := fun x => x ∈ Z) (by
  intro x
  constructor
  · intro hx p
    apply b.permute.injective
    change b.send (p.val • x) = b.send x
    rw [b.send_commute]
    exact hx p
  · intro hx p
    change p.val • b.send x = b.send x
    rw [← b.send_commute,show p.val • x = x from hx p])

theorem denote_right (w : Weyl P) (x : F) :
    b.onCells (denote w x) = denote (w*(toWeyl P h)⁻¹) (b.onFibre x) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective w
  apply Subtype.ext
  change b.send (denote (toWeyl P g) x).val =
    (denote (toWeyl P g * (toWeyl P h)⁻¹) (b.onFibre x)).val
  rw [← map_inv,← map_mul,denote_val,denote_val,b.send_pos]
  rfl

variable [Field K] (a : Box.System P K X)
    (hd : ∀ x y, a.d (b.τ x) (b.τ y) = a.d x y)

include hd in
omit [Fintype G] in
theorem fibre_entries (x y : F) :
    restriction T₀ a.d (b.onFibre x) (b.onFibre y) = restriction T₀ a.d x y := hd _ _

include hd in
theorem cells_entries (x y : Z) :
    restriction P (induced a).d (b.onCells x) (b.onCells y) =
      restriction P (induced a).d x y := b.preserves a hd _ _

def localCycle (hd : ∀ x y, a.d (b.τ x) (b.τ y) = a.d x y) :
    cycles (restriction P (induced a).d) :=
  cyclePerm b.onCells (b.cells_entries a hd)

theorem local_entries_eq :
    (b.localCycle a hd).val = restriction P (b.globalCycle a hd).val := by
  ext i j
  change (if i = b.onCells j then (1 : K) else 0) =
    (if i.val = b.permute j.val then (1 : K) else 0)
  simp only [Subtype.ext_iff]
  rfl

end Turn
end Cells
end Green

end LieVertices

end
end CommutingLifts
