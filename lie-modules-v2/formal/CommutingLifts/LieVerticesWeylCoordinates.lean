module
public import CommutingLifts.LieVerticesGridLift

/-!
# Three coordinates for the actual normalizer quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Actual Equiv
namespace Flags.Partition
open scoped Symmetry
namespace Normal
variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ}

theorem trivialSlots : P.subgroupOf (NormGroup P) ≤ (slots P X).ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro i
  induction i using Quotient.inductionOn with | _ x =>
  exact label_move (⟨g.val,Subgroup.mem_subgroupOf.mp hg⟩ : P) x

theorem trivialSlice : P.subgroupOf (NormGroup P) ≤ (permute P X).ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro y
  apply Subtype.ext
  apply Subtype.ext
  exact y.val.property (⟨g.val,Subgroup.mem_subgroupOf.mp hg⟩ : P)

variable (s : Supported P X p)
include s in
theorem trivialLinear : P.subgroupOf (NormGroup P) ≤ P.normalizerMonoidHom.ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply MulEquiv.ext
  intro k
  apply Subtype.ext
  change g.val * k.val * g.val⁻¹ = k.val
  rw [show g.val * k.val = k.val * g.val from
    congrArg Subtype.val (s.1 ⟨g.val,Subgroup.mem_subgroupOf.mp hg⟩ k),mul_inv_cancel_right]

def onSlots (P : Subgroup (Perm X)) : Weyl P →* Perm (Index P X) :=
  QuotientGroup.lift _ (slots P X) trivialSlots

def onSections (P : Subgroup (Perm X)) : Weyl P →* Perm (Sections P X) :=
  QuotientGroup.lift _ (permute P X) trivialSlice

def linear (s : Supported P X p) : Weyl P →* MulAut P :=
  QuotientGroup.lift _ P.normalizerMonoidHom (trivialLinear s)

theorem linear_mk (g : NormGroup P) :
    linear s (toWeyl P g) = P.normalizerMonoidHom g := rfl

theorem slots_mk (g : NormGroup P) : onSlots P (toWeyl P g) = slots P X g := rfl

theorem sections_mk (g : NormGroup P) : onSections P (toWeyl P g) = permute P X g := rfl

namespace Grid

variable (B : Grid P X)

def right : Perm (Index P X) →* Weyl P := (toWeyl P).comp B.includeSlots

theorem right_inv (v : Perm (Index P X)) : onSlots P (B.right v) = v :=
  B.slots_lift B 1 v

theorem right_linear (v : Perm (Index P X)) : linear s (B.right v) = 1 :=
  B.linear_lift B 1 v

theorem right_section (v : Perm (Index P X)) :
    onSections P (B.right v) B.slice = B.slice :=
  B.slices B 1 v

include B in
theorem realizes (a : X) (y : Sections P X) (u : MulAut P) (v : Perm (Index P X)) :
    ∃ g, onSections P g B.slice = y ∧ linear s g = u ∧ onSlots P g = v := by
  obtain ⟨C,rfl⟩ := represents s a y
  exact ⟨toWeyl P (B.lift C u v), B.slices C u v, B.linear_lift C u v,
    B.slots_lift C u v⟩

end Grid
end Normal
end Flags.Partition

end LieVertices

end
end CommutingLifts
