module

public import CommutingLifts.LieVerticesLocalSplitRestriction

/-!
# Turning a subfamily of copies back into bounded multiplicities
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

variable {I : Type} {m : I → ℕ}
    (J : Finset ((i : I) × Fin (m i)))

abbrev Fiber (i : I) := {r : Fin (m i) // (⟨i,r⟩ : (j : I) × Fin (m j)) ∈ J}

def count (i : I) : ℕ := Fintype.card (Fiber J i)

theorem count_le : count J ≤ m := by
  intro i
  exact (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le

def renumber : J ≃ ((i : I) × Fin (count J i)) where
  toFun j := ⟨j.val.1,Fintype.equivFin (Fiber J j.val.1) ⟨j.val.2,j.property⟩⟩
  invFun t :=
    let r := (Fintype.equivFin (Fiber J t.1)).symm t.2
    ⟨⟨t.1,r.val⟩,r.property⟩
  left_inv := by
    rintro ⟨⟨i,r⟩,h⟩
    simp only [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨i,r⟩
    exact congrArg (fun x : Fin (count J i) => (⟨i,x⟩ : (j : I) × Fin (count J j)))
      ((Fintype.equivFin (Fiber J i)).apply_symm_apply r)

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    {ρ : Representation R G A} {P : I → Subgroup G}
    {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {σ : ∀ i, Representation R (P i) (M i)}

/-- Renumber only within each label, retaining zero multiplicities. -/
def regroup (D : Higher.Components ρ (fun j : J => Norms.act (σ j.val.1))) :
    Higher.InducedCopies ρ σ (count J) where
  e := D.e.trans (LinearEquiv.piCongrLeft' R (fun j : J => Norms.induced (σ j.val.1))
    (renumber J))
  move t x j := D.move t x ((renumber J).symm j)

end
end CommutingLifts.LieVertices.LocalSplit
