module
public import CommutingLifts.LieVerticesGreenCells
public import CommutingLifts.LieVerticesGreenDoubleRead

/-!
# Right translations preserve the differential and commute with all left translations.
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

variable [Fintype G] [Fintype X] [Field K] (a : Box.System P K X)
    {h : NormGroup P} (b : Turn h X)
    (hd : ∀ x y, a.d (b.τ x) (b.τ y) = a.d x y)

namespace Turn

omit [Fintype G] [Fintype X] in
theorem same_slot (i j : G ⧸ P) :
    ((rep i * h.val⁻¹ : G) : G ⧸ P) = (rep j * h.val⁻¹ : G) ↔ i = j := by
  constructor
  · intro eq
    have he := QuotientGroup.eq.mp eq
    rw [_root_.mul_inv_rev,inv_inv] at he
    have hm := conjugate_mem h ⟨_,he⟩
    change h.val⁻¹*(h.val*(rep i)⁻¹*(rep j*h.val⁻¹))*h.val ∈ P at hm
    rw [show h.val⁻¹*(h.val*(rep i)⁻¹*(rep j*h.val⁻¹))*h.val = (rep i)⁻¹*rep j by group] at hm
    simpa only [rep_mk] using (QuotientGroup.eq.mpr hm :
      ((rep i : G) : G ⧸ P) = (rep j : G))
  · exact fun he => by rw [he]

include hd in
theorem preserves (v w : Cell P X) :
    (induced a).d (b.permute v) (b.permute w) = (induced a).d v w := by
  obtain ⟨i,x⟩ := v
  obtain ⟨j,y⟩ := w
  change (if ((rep i * h.val⁻¹ : G) : G ⧸ P) = (rep j * h.val⁻¹ : G) then
    a.d ((offset P (rep i * h.val⁻¹))⁻¹ • b.τ x) ((offset P (rep j * h.val⁻¹))⁻¹ • b.τ y)
    else 0) = if i = j then a.d x y else 0
  simp only [same_slot]
  split
  · subst j
    rw [a.hd,hd]
  · rfl

def globalCycle (hd : ∀ x y, a.d (b.τ x) (b.τ y) = a.d x y) :
    cycles (induced a).d := cyclePerm b.permute (b.preserves a hd)

theorem commutes (g : G) (x y : Cell P X) :
    (b.globalCycle a hd).val (g • x) (g • y) = (b.globalCycle a hd).val x y := by
  change (if g • x = b.send (g • y) then (1 : K) else 0) =
    (if x = b.send y then 1 else 0)
  rw [b.send_commute,(MulAction.injective g).eq_iff]

end Turn
end Cells
end Green

end LieVertices

end
end CommutingLifts
