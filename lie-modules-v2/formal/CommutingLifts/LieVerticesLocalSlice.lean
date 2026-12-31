module
public import CommutingLifts.LieVerticesSliceParts
public import CommutingLifts.LieVerticesProjectIndex

/-!
# Labels on the original summands and descent with all copies retained
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Regular

variable {K G M H Y Z ι : Type} [Field K] [Group G] [Fintype G] {P : Subgroup G}
    [Fintype (Weyl P)] [Group H] [Fintype H] [Fintype ι]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup Y] [Module K Y] [Module (MonoidAlgebra K (Weyl P)) Y]
    [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]
    [AddCommGroup Z] [Module K Z] [Module (MonoidAlgebra K H) Z] [IsScalarTower K (MonoidAlgebra K H) Z]
    {p : ℕ} [Fact p.Prime] [CharP K p] (c : Model K P M Y)
    {D : Slice K (Weyl P) H Y Z} (a : Good p D) (d : Parts K G M ι)
    {κ : ι → Type} [∀ i, Fintype (κ i)]
    (r : ∀ i, Decomposition (localize P (d.p i)) (κ i))

local notation "A" => MonoidAlgebra K G
local notation "R" => MonoidAlgebra K H

def label (D : Slice K (Weyl P) H Y Z) (i : ι) : Submodule R Z :=
  (asLinear (D.reduce (c.realize (localize P (d.p i))))).range

variable [StablePowers (End K Y)] [StablePowers (End K M)]

def row (a : Good p D) : Parts K H Z (Σ i, κ i) :=
  a.project (c.actualParts d r)

def bijection : (row c d r a).Projects ≃ d.Occurs P :=
  (a.projects (c.actualParts d r)).trans (c.occurrences d r)

theorem bijection_first (x : (row c d r a).Projects) :
    (bijection c a d r x).val = x.val.1 := rfl

theorem identified (x : (row c d r a).Projects) :
    (row c d r a).summand x.val = label c d D (bijection c a d r x).val := by
  obtain ⟨⟨i,j⟩,hj⟩ := x
  have hv := (a.projective_iff (c.actualParts d r) ⟨i,j⟩).mp hj
  have he := (c.piece_vertex d r i j hv).2
  change (asLinear (D.reduce (c.realize ((r i).p j)))).range = label c d D i
  rw [he]
  rfl

theorem compare (x y : (row c d r a).Projects) :
    Nonempty ((row c d r a).summand x.val ≃ₗ[R] (row c d r a).summand y.val) ↔
    Nonempty (d.summand (bijection c a d r x).val ≃ₗ[A] d.summand (bijection c a d r y).val) :=
  (a.same (c.actualParts d r) x.val y.val).trans
    (c.same_occurrence d r (a.projects (c.actualParts d r) x) (a.projects (c.actualParts d r) y))

include a r in
theorem label_projective (x : d.Occurs P) :
    Indecomposable R (label c d D x.val) ∧ Projective R (label c d D x.val) := by
  obtain ⟨u,rfl⟩ := (bijection c a d r).surjective x
  rw [← identified c a d r u]
  exact ⟨(row c d r a).indecomp u.val,u.property⟩

include a r in
theorem label_same (x y : d.Occurs P) :
    Nonempty (label c d D x.val ≃ₗ[R] label c d D y.val) ↔
      Nonempty (d.summand x.val ≃ₗ[A] d.summand y.val) := by
  obtain ⟨u,rfl⟩ := (bijection c a d r).surjective x
  obtain ⟨v,rfl⟩ := (bijection c a d r).surjective y
  rw [← identified c a d r u,← identified c a d r v]
  exact compare c a d r u v

variable (T : Type) [AddCommGroup T] [Module (MonoidAlgebra K H) T]

def copies [Projective R T] :
    (row c d r a).Copies T ≃
      {x : d.Occurs P // Nonempty (label c d D x.val ≃ₗ[R] T)} := by
  let b := row c d r a
  let e : {i : b.Projects // Nonempty (b.summand i.val ≃ₗ[R] T)} ≃ b.Copies T :=
    Equiv.subtypeSubtypeEquivSubtype (p := fun i => Projective R (b.summand i))
      (q := fun i => Nonempty (b.summand i ≃ₗ[R] T)) (fun ⟨f⟩ =>
      Projective.of_split f.toLinearMap f.symm.toLinearMap
        (LinearMap.ext fun x => f.symm_apply_apply x))
  refine e.symm.trans ((bijection c a d r).subtypeEquiv ?_)
  intro x
  rw [← identified c a d r x]

end Regular

end LieVertices

end
end CommutingLifts
