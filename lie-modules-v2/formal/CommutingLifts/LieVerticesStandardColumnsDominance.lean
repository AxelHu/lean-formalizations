module

public import CommutingLifts.LieVerticesStandardColumnsShape
public import CommutingLifts.LieVerticesStandardColumnsBelt

/-!
# Row-column transversality implies dominance
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t u : Tableau n)

/-- Each column of `t` meets each row of the relabelled `u` at most once. -/
def Transverse (g : Sn n) : Prop :=
  Function.Injective fun x => (u.row x, t.col (g x))

/-- In a column extending beyond the first `k` rows, use the row number
from `u`. In a shorter column keep the actual position in `t`. -/
theorem inject_top_rows (hw : Antitone t.width) {g : Sn n} (hg : t.Transverse u g)
    (k : ℕ) : ∃ f : u.TopRows k → t.TopRows k, Function.Injective f := by
  let long (j : ℕ) := ∃ z, t.col z = j ∧ k ≤ (t.row z).val
  have hchoose (x : u.TopRows k) : ∃ y : t.TopRows k,
      t.col y.val = t.col (g x.val) ∧
      (long (t.col (g x.val)) → (t.row y.val).val = (u.row x.val).val) ∧
      (¬long (t.col (g x.val)) → y.val = g x.val) := by
    by_cases h : long (t.col (g x.val))
    · obtain ⟨z, he, hz⟩ := h
      have hlt : (u.row x.val).val < (t.row z).val := lt_of_lt_of_le x.property hz
      let r : Fin t.rows := ⟨(u.row x.val).val, hlt.trans (t.row z).isLt⟩
      have hr : r < t.row z := hlt
      have hc : t.col z < t.width (t.row z) := (t.boxes z).2.isLt
      obtain ⟨w, hrow, hcol⟩ := t.letter_at r _ (hc.trans_le (hw hr.le))
      have hval : (t.row w).val = (u.row x.val).val := congrArg Fin.val hrow
      refine ⟨⟨w, hval.symm ▸ x.property⟩, hcol.trans he, fun _ => hval, ?_⟩
      exact fun hn => False.elim (hn ⟨z, he, hz⟩)
    · have hlt : (t.row (g x.val)).val < k :=
        lt_of_not_ge fun he => h ⟨_, rfl, he⟩
      exact ⟨⟨_, hlt⟩, rfl, fun he => False.elim (h he), fun _ => rfl⟩
  choose f hf using hchoose
  refine ⟨f, ?_⟩
  intro x y he
  have hc : t.col (g x.val) = t.col (g y.val) :=
    (hf x).1.symm.trans ((congrArg (fun z => t.col z.val) he).trans (hf y).1)
  apply Subtype.ext
  by_cases h : long (t.col (g x.val))
  · apply hg
    apply Prod.ext _ hc
    apply Fin.ext
    rw [← (hf x).2.1 h, ← (hf y).2.1 (hc ▸ h), he]
  · apply g.injective
    rw [← (hf x).2.2 h, ← (hf y).2.2 (hc ▸ h), he]

theorem dominates_of_transverse (hw : Antitone t.width) {g : Sn n} (hg : t.Transverse u g) :
    t.Dominates u := by
  intro k
  obtain ⟨f, hf⟩ := t.inject_top_rows u hw hg k
  rw [← t.top_count k, ← u.top_count k]
  exact Fintype.card_le_of_injective f hf

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
