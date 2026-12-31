module
public import CommutingLifts.LieVerticesLocalParts

/-!
# The first index gives a bijection on the copies of each projective label
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual.Model

open Module

variable {K G M Y ι : Type} [Field K] [Group G] [Fintype G] {P : Subgroup G}
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [AddCommGroup Y] [Module K Y]
    [Module (MonoidAlgebra K (Weyl P)) Y] [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]
    [Fintype ι] (c : Model K P M Y) (d : Parts K G M ι)

local notation "B" => MonoidAlgebra K (Weyl P)

variable {κ : ι → Type} [∀ i, Fintype (κ i)]
    (s : ∀ i, Decomposition (localize P (d.p i)) (κ i))
    {T : Type} [AddCommGroup T] [Module (MonoidAlgebra K (Weyl P)) T]
    [StablePowers (Module.End K M)]

abbrev Matches (T : Type) [AddCommGroup T] [Module B T] :=
  {i : ι // Vertex K P (d.summand i) ∧
    Nonempty (c.part (localize P (d.p i)) ≃ₗ[B] T)}

omit [StablePowers (End K M)] in
theorem match_at (i : ι) (j : κ i) (he : (s i).p j = localize P (d.p i)) :
    (c.actualParts d s).summand ⟨i,j⟩ = c.part (localize P (d.p i)) := by
  rw [c.actual_summand,he]

theorem unique_index (i : ι) (h : Vertex K P (d.summand i)) :
    ∃! j : κ i, (s i).p j = localize P (d.p i) :=
  (s i).index_of_primitive (local_primitive (d.prim i) ((d.vertex_iff P i).mp h))

variable [Projective (MonoidAlgebra K (Weyl P)) T]

theorem from_copy (i : ι) (j : κ i)
    (h : Nonempty ((c.actualParts d s).summand ⟨i,j⟩ ≃ₗ[B] T)) :
    Vertex K P (d.summand i) ∧ (s i).p j = localize P (d.p i) := by
  obtain ⟨e⟩ := h
  exact c.piece_vertex d s i j
    (Projective.of_split e.toLinearMap e.symm.toLinearMap
      (LinearMap.ext fun x => e.symm_apply_apply x))

def first (j : (c.actualParts d s).Copies T) : c.Matches d T := by
  refine ⟨j.val.1,?_⟩
  obtain ⟨⟨i,k⟩,h⟩ := j
  obtain ⟨hv,he⟩ := c.from_copy d s i k h
  refine ⟨hv,?_⟩
  change Nonempty (c.part (localize P (d.p i)) ≃ₗ[B] T)
  rwa [← c.match_at d s i k he]

theorem first_injective :
    Function.Injective (c.first d s (T := T)) := by
  rintro ⟨⟨i,j⟩,hj⟩ ⟨⟨k,l⟩,hl⟩ h
  have he : i = k := congrArg Subtype.val h
  subst k
  obtain ⟨hv,he⟩ := c.from_copy d s i j hj
  have e := (unique_index d s i hv).unique he (c.from_copy d s i l hl).2
  subst l
  rfl

theorem first_surjective :
    Function.Surjective (c.first d s (T := T)) := by
  rintro ⟨i,hv,h⟩
  obtain ⟨j,hj,_⟩ := unique_index d s i hv
  refine ⟨⟨⟨i,j⟩,?_⟩,rfl⟩
  rwa [c.match_at d s i j hj]

def localCopies : (c.actualParts d s).Copies T ≃ c.Matches d T :=
  Equiv.ofBijective (c.first d s) ⟨c.first_injective d s,c.first_surjective d s⟩

end Actual.Model

end LieVertices

end
end CommutingLifts
