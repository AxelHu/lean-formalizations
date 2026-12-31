module

public import CommutingLifts.LieVerticesStandardColumnsBelt
public import CommutingLifts.LieVerticesStandardColumnsGarnir

/-!
# An odd stabilizer in every translated Garnir belt
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) {x y : Letter n}

/-- No injection of the belt into the rows meeting the left column exists.
Otherwise sending each position to a belt position in its assigned row,
avoiding `y`, gives an injective but nonsurjective self-map. -/
theorem belt_collision (hw : Antitone t.width) (hr : t.row x = t.row y)
    (hc : t.col x < t.col y) (c : t.colGroup) :
    ∃ u v, t.Belt x y u ∧ t.Belt x y v ∧ u ≠ v ∧
      t.row (c.val⁻¹ u) = t.row (c.val⁻¹ v) := by
  let A := {u // t.Belt x y u}
  let f (u : A) := t.row (c.val⁻¹ u.val)
  have hmem (u : A) : t.col x < t.width (f u) := by
    have hi : t.col x ≤ t.col u.val := by
      rcases u.property with h | h
      · exact h.1.symm.le
      · exact hc.le.trans h.1.symm.le
    have he : t.col (c.val⁻¹ u.val) = t.col u.val := c⁻¹.property u.val
    exact lt_of_le_of_lt (hi.trans he.symm.le) (t.boxes (c.val⁻¹ u.val)).2.isLt
  have hchoose (u : A) : ∃ v : A, t.row v.val = f u ∧ v.val ≠ y := by
    obtain ⟨v, hv, hrow, hne⟩ := t.belt_row hw hr hc _ (hmem u)
    exact ⟨⟨v, hv⟩, hrow, hne⟩
  choose e he using hchoose
  have hni : ¬Function.Injective f := by
    intro hi
    have hj : Function.Injective e := by
      intro u v h
      apply hi
      rw [← (he u).1, ← (he v).1, h]
    obtain ⟨u, hu⟩ := Finite.surjective_of_injective hj ⟨y, Or.inr ⟨rfl, le_rfl⟩⟩
    exact (he u).2 (congrArg Subtype.val hu)
  obtain ⟨u, v, h, hn⟩ := Function.not_injective_iff.mp hni
  exact ⟨u, v, u.property, v.property, fun e => hn (Subtype.ext e), h⟩

theorem belt_cancels (hw : Antitone t.width) (hr : t.row x = t.row y)
    (hc : t.col x < t.col y) : t.Cancels (t.beltGroup x y) := by
  intro c
  obtain ⟨u, v, hu, hv, hn, he⟩ := t.belt_collision hw hr hc c
  have hq := t.belt_swap hu hv
  refine ⟨⟨_, hq⟩, ?_, Subtype.ext (Equiv.swap_mul_self _ _), Equiv.Perm.sign_swap hn, ?_⟩
  · intro h
    have he' : Equiv.swap u v = (1 : Sn n) := congrArg Subtype.val h
    exact hn (by simpa using (Equiv.Perm.congr_fun he' u).symm)
  · change Equiv.swap u v • t.tab c.val = _
    rw [t.smul_tab]
    symm
    have hconj := Equiv.swap_apply_apply c.val⁻¹ u v
    rw [inv_inv] at hconj
    rw [t.tab_eq, ← mul_assoc, ← hconj]
    exact swap_mem he

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
