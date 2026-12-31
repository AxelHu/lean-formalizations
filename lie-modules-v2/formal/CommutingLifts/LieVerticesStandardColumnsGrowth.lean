module

public import CommutingLifts.LieVerticesStandardColumnsScores
public import CommutingLifts.LieVerticesStandardColumnsBelt

/-!
# Increasing the column score outside the identity coset
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

open Garnir

variable {n : ℕ} (t : Tableau n)

def ColumnStrict (g : Sn n) : Prop :=
  ∀ x y, t.col x = t.col y → t.row x < t.row y → g x < g y

def RowStrict (g : Sn n) : Prop :=
  ∀ x y, t.row x = t.row y → t.col x < t.col y → g x < g y

/-- Standardness refers to the actual letters occupying boxes after relabelling. -/
def Standard (g : Sn n) : Prop := t.ColumnStrict g ∧ t.RowStrict g

def colScore := score t.col

def rowScore := score (fun x => (t.row x).val)

variable {g : Sn n} {x y : Letter n}

theorem column_le (hg : t.ColumnStrict g) (hc : t.col x = t.col y)
    (hr : t.row x ≤ t.row y) : g x ≤ g y := by
  rcases hr.eq_or_lt with e | h
  · exact le_of_eq (congrArg g (t.cell_injective (Prod.ext e hc)))
  · exact (hg _ _ hc h).le

theorem colScore_eq (g : Sn n) {s : Sn n} (hs : s ∈ t.colGroup) :
    t.colScore (g * s) = t.colScore g := by
  unfold colScore
  rw [score_mul]
  exact sum_congr rfl fun z _ => by rw [t.colGroup.inv_mem hs z]

theorem rowScore_swap (hxy : g y < g x) (hr : t.row x < t.row y) :
    t.rowScore g < t.rowScore (g * Equiv.swap x y) :=
  swap_score_lt (fun z => (t.row z).val) g hxy hr

/-- In a column-strict filling with a row inversion, every nontrivial
shuffle of the two parts of the belt strictly improves the column score. -/
theorem belt_grows (hg : t.ColumnStrict g) (hc : t.col x < t.col y) (hxy : g y < g x)
    (s : t.beltGroup x y) (hs : s.val ∉ t.colGroup) :
    t.colScore g < t.colScore (g * s.val) := by
  have hmove (z : Letter n) (he : t.col (s.val⁻¹ z) ≠ t.col z) :
      t.Belt x y z ∧ t.Belt x y (s.val⁻¹ z) :=
    t.belt_of_moves ((t.beltGroup x y).inv_mem s.property) (fun h => he (congrArg t.col h))
  apply score_lt t.col g s.val hxy
  · intro z h
    obtain ⟨hz, hw⟩ := hmove z h.ne'
    rcases hz with hleft | hright
    · exact t.column_le hg hleft.1.symm hleft.2
    · rcases hw with h' | h' <;> omega
  · intro z h
    obtain ⟨hz, hw⟩ := hmove z h.ne
    rcases hz with hleft | hright
    · rcases hw with h' | h' <;> omega
    · exact t.column_le hg hright.1 hright.2
  · by_contra! h
    exact hs (t.colGroup.inv_mem_iff.mp h)

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
