module

public import CommutingLifts.LieVerticesPolytabloidTableau

/-!
# Initial rows, padded row lengths and dominance
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n)

/-- Row lengths are extended by zero. -/
def part (i : ℕ) := if h : i < t.rows then t.width ⟨i, h⟩ else 0

abbrev TopRows (k : ℕ) := {x : Letter n // (t.row x).val < k}

def Dominates (u : Tableau n) : Prop :=
  ∀ k, ∑ i ∈ range k, u.part i ≤ ∑ i ∈ range k, t.part i

theorem part_count (i : ℕ) :
    ∑ x, (if (t.row x).val = i then 1 else 0 : ℕ) = t.part i := by
  rw [← Equiv.sum_comp t.boxes.symm, Fintype.sum_sigma]
  simp only [row, t.boxes.apply_symm_apply]
  by_cases hi : i < t.rows
  · rw [sum_eq_single (⟨i, hi⟩ : Fin t.rows)]
    · simp [part, hi]
    · intro r _ hr
      have hn : r.val ≠ i := fun he => hr (Fin.ext he)
      simp [hn]
    · exact fun h => False.elim (h (mem_univ _))
  · rw [part, dite_eq_right hi]
    exact sum_eq_zero fun r _ => sum_eq_zero fun _ _ =>
      ite_eq_right (show r.val ≠ i from fun he => hi (he ▸ r.isLt))

theorem top_count (k : ℕ) :
    Fintype.card (t.TopRows k) = ∑ i ∈ range k, t.part i := by
  unfold TopRows
  rw [Fintype.card_subtype, Finset.card_filter]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← ih, ← t.part_count, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> omega

theorem part_eq_of_dominates {u : Tableau n} (h : t.Dominates u) (h' : u.Dominates t) :
    t.part = u.part := by
  funext k
  have he (i : ℕ) : ∑ j ∈ range i, t.part j = ∑ j ∈ range i, u.part j :=
    le_antisymm (h' i) (h i)
  have hs := he (k+1)
  rw [sum_range_succ, sum_range_succ, he k] at hs
  exact Nat.add_left_cancel hs

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
