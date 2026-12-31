module

public import CommutingLifts.LieVerticesPolytabloidTableau

/-!
# Reversing rows and the equal-width column subgroup
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n)

/-- The length of the row containing the given letter. -/
def len (x : Letter n) := t.width (t.row x)

theorem len_pos (x : Letter n) : 0 < t.len x :=
  lt_of_le_of_lt (Nat.zero_le _) (t.boxes x).2.isLt

def reverse : Sn n :=
  t.boxes.trans ((Equiv.sigmaCongrRight fun _ => Fin.revPerm).trans t.boxes.symm)

theorem reverse_box (x : Letter n) :
    t.boxes (t.reverse x) = ⟨t.row x, (t.boxes x).2.rev⟩ :=
  t.boxes.apply_symm_apply _

theorem reverse_mem : t.reverse ∈ t.rowGroup := by
  intro x
  unfold row
  rw [t.reverse_box]
  rfl

theorem col_reverse (x : Letter n) :
    t.col (t.reverse x) = t.len x - (t.col x + 1) := by
  unfold col
  rw [t.reverse_box]
  exact Fin.val_rev _

theorem len_eq (x : Letter n) :
    t.len x = t.col x + t.col (t.reverse x) + 1 := by
  rw [t.col_reverse]
  have h : t.col x < t.len x := (t.boxes x).2.isLt
  omega

theorem reverse_reverse (x : Letter n) : t.reverse (t.reverse x) = x := by
  apply t.cell_injective
  apply Prod.ext
  · exact (t.reverse_mem (t.reverse x)).trans (t.reverse_mem x)
  · change t.col (t.reverse (t.reverse x)) = t.col x
    have h : t.len (t.reverse x) = t.len x := congrArg t.width (t.reverse_mem x)
    rw [t.col_reverse, h, t.len_eq x]
    omega

theorem reverse_mul : t.reverse * t.reverse = 1 :=
  Equiv.Perm.ext t.reverse_reverse

/-- These column permutations exchange letters only between rows of equal length. -/
def equalGroup : Subgroup t.colGroup :=
  (stabilizer t.len).comap t.colGroup.subtype

theorem mem_equalGroup (c : t.colGroup) :
    c ∈ t.equalGroup ↔ ∀ x, t.len (c.val x) = t.len x := Iff.rfl

/-- The usual regularity condition ignores any padded zero rows. -/
def Regular (p : ℕ) : Prop :=
  ∀ w : ℕ, 0 < w → Fintype.card {r : Fin t.rows // t.width r = w} < p

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
