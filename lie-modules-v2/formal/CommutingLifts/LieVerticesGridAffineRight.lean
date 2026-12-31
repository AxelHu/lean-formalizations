module

public import CommutingLifts.LieVerticesGridAffineKernel

/-!
# Right multiplication inside each section of the Weyl coordinate system
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
noncomputable section

open MulAction Actual Equiv
open scoped Classical

variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ} (B : Grid P X)

variable (s : Supported P X p) (a : X)

/-- The right factor D acts regularly on every section coordinate. -/
theorem coordinates_mul_inc (w : Weyl P) (d : D P) :
    B.coordinates s a (w * B.inc d) =
      ((B.coordinates s a w).1,(B.coordinates s a w).2 * d) := by
  change (onSections P (w * B.inc d) B.slice,linear s (w * B.inc d),onSlots P (w * B.inc d)) =
    (onSections P w B.slice,linear s w * d.1,onSlots P w * d.2)
  rw [map_mul,Perm.mul_apply,B.sections_inc,map_mul,B.linear_inc,map_mul,B.slots_inc]

theorem coordinates_symm_mul_inc (y : Sections P X) (c d : D P) :
    (B.coordinates s a).symm (y,c) * B.inc d = (B.coordinates s a).symm (y,c*d) := by
  apply (B.coordinates s a).injective
  rw [B.coordinates_mul_inc,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem coordinates_mul_stabilizer (w : Weyl P) (h : B.H) :
    B.coordinates s a (w * toWeyl P (B.ι h)) =
      ((B.coordinates s a w).1,(B.coordinates s a w).2 * B.π h) := by
  rw [B.quotient_eq_inc s a,B.coordinates_mul_inc]

include s a in
/-- The lift describes exactly the stabilizer of the distinguished
section in the Weyl group. -/
theorem mem_inc_range (w : Weyl P) :
    w ∈ B.inc.range ↔ onSections P w B.slice = B.slice := by
  constructor
  · rintro ⟨d,rfl⟩
    exact B.sections_inc d
  · intro hw
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective w
    let h : B.H := ⟨g.val,(B.mem_H g).mpr hw⟩
    exact ⟨B.π h,(B.quotient_eq_inc s a h).symm⟩

end
end CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
