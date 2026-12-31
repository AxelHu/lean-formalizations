module

public import CommutingLifts.LieVerticesPolytabloidReverse

/-!
# Permuting rows of a common positive length
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) (w : ℕ)

abbrev RowsOf := {r : Fin t.rows // t.width r = w}

variable {w}

theorem width_perm (s : Equiv.Perm (t.RowsOf w)) (r : Fin t.rows) :
    t.width r = t.width (Equiv.Perm.ofSubtype s r) := by
  by_cases h : t.width r = w
  · rw [Equiv.Perm.ofSubtype_apply_of_mem s h, h, (s ⟨r,h⟩).property]
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem s h]

def permuteRows (s : Equiv.Perm (t.RowsOf w)) : Sn n :=
  t.boxes.trans ((Equiv.sigmaCongr (Equiv.Perm.ofSubtype s)
    (fun r => finCongr (t.width_perm s r))).trans t.boxes.symm)

theorem permute_box (s : Equiv.Perm (t.RowsOf w)) (x : Letter n) :
    t.boxes (t.permuteRows s x) =
      ⟨Equiv.Perm.ofSubtype s (t.row x), finCongr (t.width_perm s _) (t.boxes x).2⟩ :=
  t.boxes.apply_symm_apply _

theorem permute_row (s : Equiv.Perm (t.RowsOf w)) (x : Letter n) :
    t.row (t.permuteRows s x) = Equiv.Perm.ofSubtype s (t.row x) := by
  unfold row
  rw [t.permute_box]
  rfl

theorem permute_col (s : Equiv.Perm (t.RowsOf w)) : t.permuteRows s ∈ t.colGroup := by
  intro x
  unfold col
  rw [t.permute_box]
  rfl

variable (w)

/-- A row permutation acts simultaneously in every column. -/
def rowSym : Equiv.Perm (t.RowsOf w) →* t.colGroup where
  toFun s := ⟨t.permuteRows s, t.permute_col s⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    apply t.cell_injective
    let e : Equiv.Perm (t.RowsOf w) := 1
    change (t.row (t.permuteRows e x), t.col (t.permuteRows e x)) = (t.row x, t.col x)
    rw [t.permute_row, t.permute_col e, show e = 1 from rfl, map_one]
    rfl
  map_mul' s u := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    apply t.cell_injective
    change (t.row (t.permuteRows (s * u) x), t.col (t.permuteRows (s * u) x)) =
      (t.row (t.permuteRows s (t.permuteRows u x)), t.col (t.permuteRows s (t.permuteRows u x)))
    rw [t.permute_row, t.permute_row, t.permute_row, map_mul, Equiv.Perm.mul_apply,
      t.permute_col (s * u), t.permute_col s, t.permute_col u]

theorem rowSym_injective (hw : 0 < w) : Function.Injective (t.rowSym w) := by
  intro s u h
  apply Equiv.Perm.ext
  intro r
  let x : Letter n := t.boxes.symm ⟨r.val, 0, r.property.symm ▸ hw⟩
  have hx : t.row x = r.val := by
    unfold x row
    rw [t.boxes.apply_symm_apply]
  have he : t.permuteRows s x = t.permuteRows u x := congrArg (fun z => z.val x) h
  have hr := congrArg t.row he
  rw [t.permute_row, t.permute_row, hx, Equiv.Perm.ofSubtype_apply_coe,
    Equiv.Perm.ofSubtype_apply_coe] at hr
  exact Subtype.ext hr

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
