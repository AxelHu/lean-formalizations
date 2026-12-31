module
public import CommutingLifts.LieVerticesLocalRank

/-!
# An equivalence of the full sets of vertex and projective occurrences
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open Module

namespace Parts

variable {K G M ι : Type} [Field K] [Group G] [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [Fintype ι] (d : Parts K G M ι)

abbrev Projects := {i : ι // Projective (MonoidAlgebra K G) (d.summand i)}

abbrev Occurs (P : Subgroup G) [Fintype G] :=
  {i : ι // Vertex K P (d.summand i)}

end Parts

end Actual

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
    [StablePowers (Module.End K M)]

def forget (x : (c.actualParts d s).Projects) : d.Occurs P :=
  ⟨x.val.1,(c.piece_vertex d s x.val.1 x.val.2 x.property).1⟩

theorem forget_inj : Function.Injective (c.forget d s) := by
  rintro ⟨⟨i,j⟩,hj⟩ ⟨⟨k,l⟩,hl⟩ h
  have he : i = k := congrArg Subtype.val h
  subst k
  obtain ⟨hv,he⟩ := c.piece_vertex d s i j hj
  have e := (unique_index d s i hv).unique he (c.piece_vertex d s i l hl).2
  subst l
  rfl

theorem forget_surj : Function.Surjective (c.forget d s) := by
  rintro ⟨i,hv⟩
  obtain ⟨j,hj,_⟩ := unique_index d s i hv
  refine ⟨⟨⟨i,j⟩,?_⟩,rfl⟩
  rw [c.match_at d s i j hj]
  exact (c.label_at_vertex (d.summandRet i) (d.indecomp i) hv).2

def occurrences : (c.actualParts d s).Projects ≃ d.Occurs P :=
  Equiv.ofBijective (c.forget d s) ⟨c.forget_inj d s,c.forget_surj d s⟩

theorem same_occurrence (x y : (c.actualParts d s).Projects) :
    Nonempty ((c.actualParts d s).summand x.val ≃ₗ[B] (c.actualParts d s).summand y.val) ↔
    Nonempty (d.summand (c.occurrences d s x).val ≃ₗ[MonoidAlgebra K G]
      d.summand (c.occurrences d s y).val) := by
  obtain ⟨⟨i,j⟩,hj⟩ := x
  obtain ⟨⟨k,l⟩,hl⟩ := y
  obtain ⟨hi,he⟩ := c.piece_vertex d s i j hj
  obtain ⟨hk,hf⟩ := c.piece_vertex d s k l hl
  rw [c.match_at d s i j he,c.match_at d s k l hf]
  exact c.label_same (d.summandRet i) (d.summandRet k) (d.indecomp i) (d.indecomp k) hi hk

end Actual.Model

end LieVertices

end
end CommutingLifts
