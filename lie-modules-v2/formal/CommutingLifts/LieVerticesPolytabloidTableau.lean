module

public import CommutingLifts.LieVerticesDynkin

/-!
# Finite tableaux and the two stabilizers
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

/-- A tableau records the box containing each letter. Rows may be permuted,
and empty rows are allowed. Column numbers start at zero. -/
structure Tableau (n : ℕ) where
  rows : ℕ
  width : Fin rows → ℕ
  boxes : Letter n ≃ (Σ r, Fin (width r))

namespace Tableau

variable {n m : ℕ}

/-- A filling exists for every list of row lengths of the prescribed sum. -/
def ofWidths (w : Fin m → ℕ) (h : ∑ r, w r = n) : Tableau n where
  rows := m
  width := w
  boxes := Fintype.equivOfCardEq (by simp [Letter, Nat.card_Icc, Fintype.card_sigma, h])

def ofList (w : List ℕ) (h : w.sum = n) : Tableau n :=
  ofWidths w.get (by rw [← List.sum_ofFn, List.ofFn_get, h])

variable (t : Tableau n)

def row (x : Letter n) : Fin t.rows := (t.boxes x).1

def col (x : Letter n) : ℕ := (t.boxes x).2.val

def cell (x : Letter n) : Fin t.rows × ℕ := (t.row x, t.col x)

theorem cell_injective : Function.Injective t.cell := by
  intro x y h
  apply t.boxes.injective
  change ((t.boxes x).1, (t.boxes x).2.val) = ((t.boxes y).1, (t.boxes y).2.val) at h
  generalize t.boxes x = a, t.boxes y = b at *
  rcases a with ⟨r, i⟩
  rcases b with ⟨s, j⟩
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  have hij : i = j := Fin.ext h
  cases hij
  rfl

def stabilizer {A : Type} (f : Letter n → A) : Subgroup (Sn n) where
  carrier := {g | ∀ x, f (g x) = f x}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh x := (hg (h x)).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg (g⁻¹ x)).symm

theorem swap_mem {A : Type} {f : Letter n → A} {x y : Letter n} (h : f x = f y) :
    Equiv.swap x y ∈ stabilizer f := by
  intro z
  by_cases hx : z = x
  · rw [hx, Equiv.swap_apply_left, h]
  by_cases hy : z = y
  · rw [hy, Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

def rowGroup : Subgroup (Sn n) := stabilizer t.row

def colGroup : Subgroup (Sn n) := stabilizer t.col

theorem row_col_eq_one {g : Sn n} (hr : g ∈ t.rowGroup) (hc : g ∈ t.colGroup) :
    g = 1 := by
  exact Equiv.Perm.ext fun x => t.cell_injective (Prod.ext (hr x) (hc x))

/-- The row tabloid of a relabelling is the corresponding left coset. -/
abbrev Tabloid := Sn n ⧸ t.rowGroup

def tab (g : Sn n) : t.Tabloid := QuotientGroup.mk g

theorem smul_tab (g h : Sn n) : g • t.tab h = t.tab (g * h) := rfl

theorem tab_eq (g h : Sn n) : t.tab g = t.tab h ↔ g⁻¹ * h ∈ t.rowGroup :=
  QuotientGroup.eq

theorem col_free {c : t.colGroup} (h : t.tab c.val = t.tab 1) : c = 1 := by
  apply Subtype.ext
  exact t.row_col_eq_one (by simpa using (t.tab_eq 1 c.val).mp h.symm) c.property

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
