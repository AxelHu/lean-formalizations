module

public import CommutingLifts.LieVerticesAffineRegularSuspend
public import CommutingLifts.LieVerticesCellCount
public import CommutingLifts.LieVerticesShortInterval

/-!
# Columns as complements in the original flag order
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module OrderDual

namespace View

variable {P D : Type} [Lattice P]
    [Lattice D] (d : P ≃o Dᵒᵈ)
    {x y z H : P} {i j : D}

def tag (x : P) := ofDual (d x)
def back (i : D) := d.symm (toDual i)

@[simp] theorem back_tag (x : P) : back d (tag d x) = x := d.symm_apply_apply _
@[simp] theorem tag_back (i : D) : tag d (back d i) = i := congrArg ofDual (d.apply_symm_apply _)
theorem tag_le : tag d x ≤ tag d y ↔ y ≤ x := d.le_iff_le
theorem tag_lt : tag d x < tag d y ↔ y < x := d.lt_iff_lt
theorem back_le : back d i ≤ back d j ↔ j ≤ i := d.symm.le_iff_le
theorem back_lt : back d i < back d j ↔ j < i := d.symm.lt_iff_lt

theorem tag_inj : Function.Injective (tag d) := fun _ _ h => d.injective (ofDual.injective h)

variable [BoundedOrder P] [BoundedOrder D]

@[simp] theorem tag_bot : tag d ⊥ = ⊤ := congrArg ofDual d.map_bot
@[simp] theorem tag_top : tag d ⊤ = ⊥ := congrArg ofDual d.map_top
@[simp] theorem back_top : back d ⊤ = ⊥ := d.symm.map_bot
@[simp] theorem back_bot : back d ⊥ = ⊤ := d.symm.map_top

variable [Geometry P]

def height (i : D) := dim (⊤ : P) - dim (back d i)

omit [BoundedOrder D] in
theorem increasing : StrictMono (height d) := by
  intro i j h
  have hi := Geometry.mono ((back_lt d).mpr h)
  have hj := dim_le (show back d i ≤ ⊤ from le_top)
  unfold height
  omega

theorem whole : height d ⊤ = dim (⊤ : P) := by simp [height,Geometry.zero]

theorem is_column (hz : dim z = 1) (he : z ≤ H) (x : P) :
    (tag d x ⊔ tag d z = ⊤ ∧ tag d x ⊓ tag d z = tag d H) ↔
      Cut H x ∧ ¬ z ≤ x := by
  have h₁ : tag d x ⊔ tag d z = tag d (x ⊓ z) := congrArg ofDual (map_inf d x z).symm
  have h₂ : tag d x ⊓ tag d z = tag d (x ⊔ z) := congrArg ofDual (map_sup d x z).symm
  rw [h₁,h₂,← tag_bot d,(tag_inj d).eq_iff,(tag_inj d).eq_iff]
  have hm := Geometry.modular x z
  constructor
  · rintro ⟨hx,rfl⟩
    rw [hx,Geometry.zero,hz,add_zero] at hm
    exact ⟨⟨le_sup_left,hm⟩,fun h => one_ne_zero
      (hz.symm.trans (dim_bot.mpr ((inf_eq_right.mpr h).symm.trans hx)))⟩
  · rintro ⟨h,hn⟩
    have hx : x ⊓ z = ⊥ := by rw [inf_comm,atom_inf hz hn]
    rw [hx,Geometry.zero,hz,add_zero] at hm
    exact ⟨hx,dim_eq (sup_le h.le he) (by rw [hm,h.gap])⟩

abbrev C (H z : P) := Flags.Complement (tag d H) (tag d z) ⊤

theorem split (hz : dim z = 1) (he : z ≤ H) (i : C d H z) :
    Cut H (back d i.val) ∧ ¬z ≤ back d i.val :=
  (is_column d hz he _).mp (by rw [tag_back]; exact i.property)

def equivCol (hz : dim z = 1) (he : z ≤ H) : C d H z ≃ Col H z where
  toFun i := ⟨back d i.val,split d hz he i⟩
  invFun c := ⟨tag d c.val,(is_column d hz he _).mpr c.property⟩
  left_inv _ := Subtype.ext (tag_back d _)
  right_inv _ := Subtype.ext (back_tag d _)

theorem anti (hz : dim z = 1) (he : z ≤ H)
    (i j : C d H z) (h : i.val ≤ j.val) : i = j := by
  apply (equivCol d hz he).injective
  apply Subtype.ext
  apply Eq.symm
  have hi := (split d hz he i).1.gap
  have hj := (split d hz he j).1.gap
  change back d j.val = back d i.val
  exact dim_eq ((back_le d).mpr h) (by omega)

theorem short (hz : dim z = 1) (he : z ≤ H)
    (i : C d H z) : Flags.Short (tag d H) i.val := by
  intro j h hj
  have h₁ := (back_le d).mpr h
  rw [back_tag] at h₁
  have h₂ := (back_le d).mpr hj
  have hg := (split d hz he i).1.gap
  by_cases ht : j = tag d H
  · exact Or.inl ht
  have hh : back d j < H := lt_of_le_of_ne h₁ fun h' =>
    ht ((tag_back d _).symm.trans (congrArg _ h'))
  have hu := Geometry.mono hh
  exact Or.inr ((tag_back d _).symm.trans
    ((congrArg (tag d) (dim_eq h₂ (by omega))).symm.trans (tag_back d _)))

end View

end
end CommutingLifts.LieVertices.AffineRegular
