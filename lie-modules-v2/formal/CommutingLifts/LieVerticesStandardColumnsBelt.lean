module

public import CommutingLifts.LieVerticesPolytabloidCross

/-!
# Garnir belts and rows meeting the left column
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n)

/-- The part of the left column at and below `x`, together with
the part of the right column at and above `y`. -/
def Belt (x y z : Letter n) : Prop :=
  (t.col z = t.col x ∧ t.row x ≤ t.row z) ∨
  (t.col z = t.col y ∧ t.row z ≤ t.row y)

def beltGroup (x y : Letter n) : Subgroup (Sn n) where
  carrier := {s | ∀ z, ¬t.Belt x y z → s z = z}
  one_mem' := fun _ _ => rfl
  mul_mem' {s u} hs hu z hz := by rw [Equiv.Perm.mul_apply, hu z hz, hs z hz]
  inv_mem' {s} hs z hz := by
    apply s.injective
    exact (s.apply_symm_apply z).trans (hs z hz).symm

variable {x y : Letter n}

theorem belt_swap {u v : Letter n} (hu : t.Belt x y u) (hv : t.Belt x y v) :
    Equiv.swap u v ∈ t.beltGroup x y := by
  intro z hz
  exact Equiv.swap_apply_of_ne_of_ne (fun e => hz (e.symm ▸ hu)) (fun e => hz (e.symm ▸ hv))

theorem belt_of_moves {s : Sn n} (hs : s ∈ t.beltGroup x y) {z : Letter n} (h : s z ≠ z) :
    t.Belt x y z ∧ t.Belt x y (s z) := by
  exact ⟨by_contra fun hz => h (hs z hz),
    by_contra fun hz => h (s.injective (hs (s z) hz))⟩

theorem letter_at (r : Fin t.rows) (j : ℕ) (h : j < t.width r) :
    ∃ z, t.row z = r ∧ t.col z = j := by
  have hm : (r, j) ∈ t.boxesSet := (t.mem_boxesSet _).mpr h
  obtain ⟨z, _, hz⟩ := mem_image.mp hm
  exact ⟨z, Prod.mk.inj hz⟩

/-- Each row meeting the left column has a belt position other than `y`. -/
theorem belt_row (hw : Antitone t.width) (hr : t.row x = t.row y)
    (hc : t.col x < t.col y) (r : Fin t.rows) (h : t.col x < t.width r) :
    ∃ z, t.Belt x y z ∧ t.row z = r ∧ z ≠ y := by
  by_cases he : t.row x ≤ r
  · obtain ⟨z, hz, hj⟩ := t.letter_at r (t.col x) h
    refine ⟨z, Or.inl ⟨hj, hz.symm ▸ he⟩, hz, ?_⟩
    exact fun e => hc.ne (hj.symm.trans (congrArg t.col e))
  · have hlt : r < t.row y := hr ▸ lt_of_not_ge he
    have hy : t.col y < t.width (t.row y) := (t.boxes y).2.isLt
    obtain ⟨z, hz, hj⟩ := t.letter_at r (t.col y) (hy.trans_le (hw hlt.le))
    refine ⟨z, Or.inr ⟨hj, hz.symm ▸ hlt.le⟩, hz, ?_⟩
    exact fun e => hlt.ne (hz.symm.trans (congrArg t.row e))

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
