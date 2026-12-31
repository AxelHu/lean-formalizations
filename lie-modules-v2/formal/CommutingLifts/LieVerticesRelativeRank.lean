module
public import CommutingLifts.LieVerticesFlagCore

/-!
# Graded modular intervals and a hyperplane cut
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

/-- The data used below hold for the lattice of subspaces of a finite vector space. -/
class Geometry (P : Type) [Lattice P] [OrderBot P] where
  dim : P → ℕ
  zero : dim ⊥ = 0
  mono : StrictMono dim
  modular (x y : P) : dim (x ⊔ y) + dim (x ⊓ y) = dim x + dim y
  atom {x y : P} : ¬x ≤ y → ∃ a ≤ x, dim a = 1 ∧ ¬a ≤ y

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P] {x y z E H Y : P}

theorem dim_le (h : x ≤ y) : dim x ≤ dim y := Geometry.mono.monotone h

theorem dim_eq (h : x ≤ y) (he : dim y ≤ dim x) : x = y :=
  h.eq_or_lt.resolve_right (fun hl => (Geometry.mono hl).not_ge he)

theorem dim_bot : dim x = 0 ↔ x = ⊥ :=
  ⟨fun h => (dim_eq bot_le (by rw [h,Geometry.zero])).symm,fun h => by rw [h,Geometry.zero]⟩

theorem atom_inf (hx : dim x = 1) (hne : ¬x ≤ y) : x ⊓ y = ⊥ := by
  have ht : x ⊓ y < x := inf_lt_left.mpr hne
  have := Geometry.mono ht
  exact dim_bot.mp (by omega)

/-- A codimension-one cut of E by H. -/
structure Cut (E H : P) : Prop where
  le : H ≤ E
  gap : dim E = dim H + 1

def Side (E H x : P) := x ≤ E ∧ ¬x ≤ H

def Rise (E H y x : P) := Side E H x ∧ x ⊓ H = y

def Point (E H x : P) := Side E H x ∧ dim x = 1

theorem Point.rise (hx : Point E H x) : Rise E H ⊥ x :=
  ⟨hx.1,atom_inf hx.2 hx.1.2⟩

omit [OrderBot P] [Geometry P] in
theorem Side.up (hx : Side E H x) (hy : x ≤ y) (he : y ≤ E) : Side E H y :=
  ⟨he,fun h => hx.2 (hy.trans h)⟩

theorem Cut.diff (h : Cut E H) (hx : Side E H x) :
    dim x = dim (x ⊓ H) + 1 := by
  have h₁ := dim_le (sup_le hx.1 h.le)
  have h₂ := Geometry.mono (inf_lt_left.mpr hx.2)
  have h₃ := Geometry.modular x H
  have h₄ := h.gap
  omega

theorem Cut.rise_dim (h : Cut E H) (hx : Rise E H y x) : dim x = dim y + 1 :=
  (h.diff hx.1).trans (congrArg (· + 1) (congrArg dim hx.2))

theorem Cut.lift (h : Cut E H) (hx : Side E H x) (hxy : x ⊓ H ≤ y) (hy : y ≤ H) :
    Rise E H y (x ⊔ y) := by
  have hz := hx.up (le_sup_left (b := y)) (sup_le hx.1 (hy.trans h.le))
  refine ⟨hz,(dim_eq (le_inf le_sup_right hy) ?_).symm⟩
  have hi : x ⊓ y = x ⊓ H :=
    le_antisymm (inf_le_inf_left _ hy) (le_inf inf_le_left hxy)
  have h₁ := h.diff hx
  have h₂ := h.diff hz
  have h₃ := Geometry.modular x y
  rw [hi] at h₃
  omega

theorem Cut.recover (h : Cut E H) (hx : Side E H x) (hxy : x ≤ y) (hy : y ≤ E) :
    x ⊔ (y ⊓ H) = y := by
  have hz := h.lift hx (inf_le_inf_right _ hxy) inf_le_right
  exact dim_eq (sup_le hxy inf_le_left)
    (by rw [h.rise_dim hz,h.diff (hx.up hxy hy)])

theorem Cut.intersect (h : Cut E H) (hx : Side E H x) (hy : y ≤ H)
    (hyx : y ≤ x) (hr : dim x = dim y + 1) : x ⊓ H = y :=
  (dim_eq (le_inf hyx hy) (by have := h.diff hx; omega)).symm

omit [OrderBot P] [Geometry P] in
theorem intersect_side (x : P) (hY : Y ≤ H) :
    (x ⊓ H) ⊓ Y = x ⊓ Y := by rw [inf_assoc,inf_eq_right.mpr hY]

theorem Cut.descend (h : Cut E H) (hx : Side E H x) {q : P} (hq : q ≤ x ⊓ H) :
    ∃ t ≤ x, Rise E H q t := by
  obtain ⟨l,hl,hd,hne⟩ := Geometry.atom hx.2
  exact ⟨l ⊔ q,sup_le hl (hq.trans inf_le_left),
    h.lift ⟨hl.trans hx.1,hne⟩ (by rw [atom_inf hd hne]; exact bot_le)
      (hq.trans inf_le_right)⟩

end
end CommutingLifts.LieVertices.Relative
