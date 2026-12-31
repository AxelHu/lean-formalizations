module

public import CommutingLifts.LieVerticesGridAffineStabilizer

/-!
# A common offset on all the columns of the grid
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
noncomputable section

open MulAction Actual Equiv
open scoped Classical

variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ} (B : Grid P X)

/-- This extensionality also covers an empty grid, when all permutations
of X and hence all elements of P coincide. -/
theorem eq_on_slots {P : Subgroup (Perm X)} {u v : P}
    (h : ∀ _ : Index P X, u = v) : u = v := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact congrArg (fun k : P => k.val x) (h (label P x))

/-- Equality of row coordinates is exactly the section relation preserved by H. -/
theorem same_row (h : B.H) {x y : X} (he : B.coord x = B.coord y) :
    B.coord (h.val x) = B.coord (h.val y) := by
  rw [← B.slice_iff,← B.preserves h]
  change B.coord (h.val⁻¹ (h.val x)) = B.coord (h.val⁻¹ (h.val y))
  rw [show h.val⁻¹ (h.val x) = x from h.val.symm_apply_apply _,
    show h.val⁻¹ (h.val y) = y from h.val.symm_apply_apply _]
  exact he

theorem has_offset (h : B.H) :
    ∃ t : P, ∀ i : Index P X, B.coord (h.val (B.e (1,i))) = t := by
  rcases isEmpty_or_nonempty (Index P X) with hem|hj
  · exact ⟨1,fun i => isEmptyElim i⟩
  · exact ⟨B.coord (h.val (B.e (1,hj.some))),fun i => B.same_row h (by rw [point,point])⟩

def shiftPart (h : B.H) : P := (B.has_offset h).choose

theorem shift_eq (h : B.H) (i : Index P X) :
    B.coord (h.val (B.e (1,i))) = B.shiftPart h :=
  (B.has_offset h).choose_spec i

theorem first_coordinate (h : B.H) (k : P) (i : Index P X) :
    B.coord (h.val (B.e (k,i))) = (B.π h).1 k * B.shiftPart h := by
  have he : B.e (k,i) = k • B.e (1,i) := by rw [← B.step,mul_one]
  rw [he,B.π_fst]
  change B.coord ((B.ι h).val • k • B.e (1,i)) = _
  rw [← conjugation,B.offset]
  exact congrArg (P.normalizerMonoidHom (B.ι h) k * ·) (B.shift_eq h i)

theorem second_coordinate (h : B.H) (k : P) (i : Index P X) :
    label P (h.val (B.e (k,i))) = (B.π h).2 i := by
  have he := on_label (B.ι h) (B.e (k,i))
  rw [B.position] at he
  exact he.symm

end
end CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
