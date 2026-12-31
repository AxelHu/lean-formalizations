module

public import CommutingLifts.LieVerticesStandardColumnsStraighten

/-!
# The standard columns span the Specht module
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n)

/-- The index set contains exactly the relabellings increasing both down
columns and across rows. -/
abbrev Standards := {g // t.Standard g}

def standardColumns (g : t.Standards) : Sn n := g.val

/-- Relabellings and bijective fillings of the diagram give equivalent data. -/
def fillings : Sn n ≃ ((Σ r, Fin (t.width r)) ≃ Letter n) where
  toFun g := t.boxes.symm.trans g
  invFun f := t.boxes.trans f
  left_inv g := by
    apply Equiv.Perm.ext
    intro x
    simp
  right_inv f := by
    apply Equiv.ext
    intro x
    simp

theorem filling_apply (g : Sn n) (x : Letter n) : t.fillings g (t.boxes x) = g x := by
  change g (t.boxes.symm (t.boxes x)) = _
  rw [t.boxes.symm_apply_apply]

theorem standard_iff (g : Sn n) : t.Standard g ↔
    (∀ r s (j : Fin (t.width r)) (k : Fin (t.width s)),
      j.val = k.val → r < s → t.fillings g ⟨r, j⟩ < t.fillings g ⟨s, k⟩) ∧
    (∀ r (j k : Fin (t.width r)),
      j < k → t.fillings g ⟨r, j⟩ < t.fillings g ⟨r, k⟩) := by
  constructor
  · rintro ⟨hc, hr⟩
    constructor
    · intro r s j k he hlt
      apply hc (t.boxes.symm ⟨r, j⟩) (t.boxes.symm ⟨s, k⟩)
      · unfold col
        rw [t.boxes.apply_symm_apply, t.boxes.apply_symm_apply]
        exact he
      · unfold row
        rw [t.boxes.apply_symm_apply, t.boxes.apply_symm_apply]
        exact hlt
    · intro r j k hlt
      apply hr (t.boxes.symm ⟨r, j⟩) (t.boxes.symm ⟨r, k⟩)
      · simp [row]
      · unfold col
        rw [t.boxes.apply_symm_apply, t.boxes.apply_symm_apply]
        exact hlt
  · rintro ⟨hc, hr⟩
    constructor
    · intro x y he hlt
      rw [← t.filling_apply g x, ← t.filling_apply g y]
      exact hc _ _ _ _ he hlt
    · intro x y he hlt
      rw [← t.filling_apply g x, ← t.filling_apply g y]
      unfold row at he
      unfold col at hlt
      generalize t.boxes x = a, t.boxes y = b at *
      rcases a with ⟨r, i⟩
      rcases b with ⟨s, j⟩
      change r = s at he
      subst s
      exact hr r i j hlt

variable (K : Type) [Field K]

theorem full_of_standards (hw : Antitone t.width) {I : Type} (f : I → Sn n)
    (hf : ∀ g, t.Standard g → ∃ i, f i = g) : t.Full K f := by
  let V := Submodule.span K (Set.range fun i => t.orbit K (f i))
  have h : ∀ g, t.Standard g → t.orbit K g ∈ V := by
    intro g hg
    obtain ⟨i, rfl⟩ := hf g hg
    exact Submodule.subset_span ⟨i, rfl⟩
  have htop : Submodule.span K (Set.range (t.orbit K)) = ⊤ := t.full_all K
  apply top_unique
  rw [← htop]
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  exact t.straighten K hw V h g

theorem full_standard (hw : Antitone t.width) : t.Full K t.standardColumns :=
  t.full_of_standards K hw t.standardColumns fun g hg => ⟨⟨g, hg⟩, rfl⟩

theorem list_standard (w : List ℕ) (hs : w.sum = n) (hw : w.SortedGE) :
    (ofList w hs).Full K (ofList w hs).standardColumns :=
  (ofList w hs).full_standard K hw.antitone_get

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
