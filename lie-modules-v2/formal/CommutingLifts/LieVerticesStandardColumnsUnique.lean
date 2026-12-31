module

public import CommutingLifts.LieVerticesStandardColumnsFull

/-!
# Uniqueness of an increasing filling in a row or column orbit
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

private theorem increasing_unique {n : ℕ} {A B : Type} [LinearOrder B]
    (a : Letter n → A) (b : Letter n → B) (g s : Sn n)
    (hab : ∀ x y, a x = a y → b x = b y → x = y)
    (hs : ∀ x, a (s x) = a x)
    (hg : ∀ x y, a x = a y → b x < b y → g x < g y)
    (hg' : ∀ x y, a x = a y → b x < b y → (g * s) x < (g * s) y) :
    s = 1 := by
  apply Equiv.Perm.ext
  intro z
  change s z = z
  by_contra hz
  let U := univ.filter fun x => s x ≠ x
  obtain ⟨x, hx, hmin⟩ := U.exists_min_image b ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
  have hn := (mem_filter.mp hx).2
  have h₁ : b x < b (s x) := by
    apply lt_of_le_of_ne (hmin _ (mem_filter.mpr ⟨mem_univ _, s.injective.ne hn⟩))
    exact fun h => hn (hab _ _ (hs x) h.symm)
  let y := s⁻¹ x
  have hy : s y = x := s.apply_symm_apply x
  have hne : x ≠ y := fun h => hn ((congrArg s h).trans hy)
  have ha : a x = a y := (congrArg a hy.symm).trans (hs y)
  have h₂ : b x < b y := by
    apply lt_of_le_of_ne (hmin y (mem_filter.mpr ⟨mem_univ _, hy ▸ hne⟩))
    exact fun h => hne (hab _ _ ha h)
  have hgt := hg' x y ha h₂
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hy] at hgt
  exact (hg x (s x) (hs x).symm h₁).not_ge hgt.le

namespace Tableau

variable {n : ℕ} (t : Tableau n) {g : Sn n}

theorem column_unique (hg : t.ColumnStrict g) (s : t.colGroup)
    (hs : t.ColumnStrict (g * s.val)) : s = 1 :=
  Subtype.ext (increasing_unique t.col t.row g s.val
    (fun _ _ hc hr => t.cell_injective (Prod.ext hr hc)) s.property hg hs)

theorem row_unique {h : Sn n} (hg : t.RowStrict g) (hh : t.RowStrict h)
    (he : t.tab g = t.tab h) : g = h := by
  let s := g⁻¹ * h
  have hs : s ∈ t.rowGroup := (t.tab_eq _ _).mp he
  have hmul : g * s = h := mul_inv_cancel_left _ _
  have h' : t.RowStrict (g * s) := hmul.symm ▸ hh
  have ho : s = 1 := increasing_unique t.row t.col g s
    (fun _ _ hr hc => t.cell_injective (Prod.ext hr hc)) hs hg h'
  exact inv_mul_eq_one.mp ho

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
