module

public import CommutingLifts.LieVerticesHigherBarModel
public import Mathlib.GroupTheory.Complement

/-!
# The complements of the vertical cyclic factor are exactly graphs
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Line

variable {G B : Type} [Group G] [CommGroup B]

abbrev axis (G B : Type) [Group G] [Group B] := (MonoidHom.fst G B).ker

abbrev Complements (G B : Type) [Group G] [Group B] :=
  {D : Subgroup (G × B) // Subgroup.IsComplement' D (axis G B)}

theorem unique_iff (D : Subgroup (G × B)) :
    Subgroup.IsComplement' D (axis G B) ↔ ∀ x : G, ∃! b : B, (x,b) ∈ D := by
  rw [Subgroup.isComplement'_def,Subgroup.isComplement_iff_bijective]
  constructor
  · rintro ⟨hi,hs⟩ x
    obtain ⟨⟨u,v⟩,he⟩ := hs (x,1)
    have hv : v.val.1 = 1 := v.property
    have hu : u.val.1 = x := by
      have h : u.val.1 * v.val.1 = x := congrArg Prod.fst he
      rwa [hv,mul_one] at h
    refine ⟨u.val.2,hu ▸ u.property,?_⟩
    intro b hb
    let y : D := ⟨(x,b),hb⟩
    let z : axis G B := ⟨(1,b⁻¹),rfl⟩
    have hy : y.val*z.val = (x,1) := Prod.ext (mul_one _) (mul_inv_cancel _)
    exact congrArg (fun t : D × axis G B => t.1.val.2)
      (hi (a₁ := (y,z)) (a₂ := (u,v)) (hy.trans he.symm))
  intro h
  constructor
  · rintro ⟨x,y⟩ ⟨u,v⟩ e
    have hf : x.val.1 * y.val.1 = u.val.1 * v.val.1 := congrArg Prod.fst e
    rw [show y.val.1 = 1 from y.property,show v.val.1 = 1 from v.property,
      mul_one,mul_one] at hf
    have hx : x = u := by
      apply Subtype.ext
      refine Prod.ext hf ((h x.val.1).unique x.property ?_)
      rw [hf]
      exact u.property
    subst u
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel (show x.val*y.val = x.val*v.val from e)))
  rintro ⟨x,b⟩
  obtain ⟨a,ha,_⟩ := h x
  exact ⟨(⟨(x,a),ha⟩,⟨(1,a⁻¹*b),rfl⟩),Prod.ext (mul_one _) (mul_inv_cancel_left _ _)⟩

end Line

end
end CommutingLifts.LieVertices.Higher
