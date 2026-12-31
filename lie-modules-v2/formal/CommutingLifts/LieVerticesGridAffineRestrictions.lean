module

public import CommutingLifts.LieVerticesGridAffineAction
public import CommutingLifts.LieVerticesGridAffineLift

/-!
# Translations and linear lifts on the affine coordinate
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
noncomputable section

open MulAction Actual Equiv
open scoped Classical

variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ} (B : Grid P X)

/-- The subgroup P acts by genuine left translation. -/
theorem aff_left (u k : P) :
    B.aff (Subgroup.inclusion B.le_H u) k = u * k := by
  apply eq_on_slots
  intro i
  have h := B.aff_coord (Subgroup.inclusion B.le_H u) (B.e (k,i))
  rw [B.point] at h
  exact h.symm.trans ((B.offset u (B.e (k,i))).trans (by rw [B.point]))

theorem aff_left_eq (u : P) :
    B.aff (Subgroup.inclusion B.le_H u) = Equiv.mulLeft u :=
  Equiv.ext (B.aff_left u)

@[simp] theorem aff_l_apply (d : D P) (k : P) : B.aff (B.l d) k = d.1 k := by
  apply eq_on_slots
  intro i
  have h := B.aff_coord (B.l d) (B.e (k,i))
  rw [B.l_apply,B.point,B.point] at h
  exact h.symm

theorem aff_l (d : D P) : B.aff (B.l d) = d.1.toEquiv :=
  Equiv.ext (B.aff_l_apply d)

theorem aff_l_hom : B.aff.comp B.l = (MulAut.toPerm P).comp (MonoidHom.fst _ (Perm (Index P X))) :=
  MonoidHom.ext B.aff_l

end
end CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
