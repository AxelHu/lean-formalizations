module

public import CommutingLifts.LieVerticesGridAffineOffset

/-!
# The affine action on P and the diagonal action in grid coordinates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
noncomputable section

open MulAction Actual Equiv
open scoped Classical

variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ} (B : Grid P X)

/-- First apply the conjugation automorphism, then multiply on the right
by the common offset. This order works even for a noncommutative P. -/
def rowPerm (h : B.H) : Perm P :=
  (B.π h).1.toEquiv.trans (Equiv.mulRight (B.shiftPart h))

theorem rowPerm_apply (h : B.H) (k : P) (i : Index P X) :
    h.val (B.e (k,i)) = B.e (B.rowPerm h k,(B.π h).2 i) := by
  have he := B.recover (h.val (B.e (k,i)))
  rw [B.first_coordinate,B.second_coordinate] at he
  exact he.symm

/-- The actual permutation action on the row coordinates of the grid. -/
def aff : B.H →* Perm P where
  toFun := B.rowPerm
  map_one' := by
    apply Equiv.ext
    intro k
    apply eq_on_slots
    intro i
    exact (B.first_coordinate 1 k i).symm.trans (B.point k i)
  map_mul' h g := by
    apply Equiv.ext
    intro k
    apply eq_on_slots
    intro i
    have he := B.rowPerm_apply (h*g) k i
    rw [Subgroup.coe_mul,Perm.mul_apply,B.rowPerm_apply g,B.rowPerm_apply h] at he
    exact (congrArg Prod.fst (B.e.injective he)).symm

theorem aff_apply (h : B.H) (k : P) (i : Index P X) :
    h.val (B.e (k,i)) = B.e (B.aff h k,(B.π h).2 i) :=
  B.rowPerm_apply h k i

theorem aff_one (h : B.H) : B.aff h 1 = B.shiftPart h := by
  change (B.π h).1 1 * B.shiftPart h = _
  rw [map_one,one_mul]

theorem aff_formula (h : B.H) (k : P) :
    B.aff h k = (B.π h).1 k * B.aff h 1 := by
  rw [B.aff_one]
  rfl

theorem aff_coord (h : B.H) (x : X) : B.coord (h.val x) = B.aff h (B.coord x) := by
  obtain ⟨⟨k,i⟩,rfl⟩ := B.e.surjective x
  rw [B.aff_apply,B.point,B.point]

end
end CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
