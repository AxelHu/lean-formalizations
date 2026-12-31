module
public import CommutingLifts.LieVerticesRefine

/-!
# Every comparison refines a global decomposition into actual local summands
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

include c in
/-- Refine in the actual local ring, without changing the index of a
    global projector that survives primitively. -/
theorem refinement [FiniteDimensional K Y] :
    ∃ (κ : ι → Type) (_ : ∀ i, Fintype (κ i)),
      Nonempty (∀ i, Decomposition (localize P (d.p i)) (κ i)) := by
  let : IsArtinian B Y := isArtinian_of_tower K (inferInstance : IsArtinian K Y)
  have h (i : ι) : ∃ (κ : Type) (_ : Fintype κ),
      Nonempty (Decomposition (localize P (d.p i)) κ) := by
    obtain ⟨κ,fκ,⟨s⟩⟩ := decompose (((d.prim i).idem.map (localize P)).map c.onEnd)
    refine ⟨κ,fκ,⟨?_⟩⟩
    simpa only [RingEquiv.symm_apply_apply] using s.map c.onEnd.symm
  choose κ f e using h
  exact ⟨κ,f,⟨fun i => Classical.choice (e i)⟩⟩

variable {κ : ι → Type} [∀ i, Fintype (κ i)]
    (s : ∀ i, Decomposition (localize P (d.p i)) (κ i))

def pieces : Decomposition (1 : localRing P (End K M)) (Σ i, κ i) :=
  Decomposition.flatten (fun i => localize P (d.p i)) s
    (localized_orthogonal _ d.orthogonal) (by rw [← map_sum,d.total,map_one])

def actualParts : Parts K (Weyl P) Y (Σ i, κ i) where
  p j := c.realize ((pieces d s).p j)
  prim j := primitive_map c.realize ((pieces d s).prim j)
  orthogonal i j h := by rw [← map_mul, (pieces d s).orthogonal i j h,map_zero]
  total := by rw [← map_sum, (pieces d s).total, map_one]

theorem actual_summand (i : ι) (j : κ i) :
    (c.actualParts d s).summand ⟨i,j⟩ = c.part ((s i).p j) := rfl

variable [StablePowers (Module.End K M)]

theorem piece_vertex (i : ι) (j : κ i)
    (hp : Projective B ((c.actualParts d s).summand ⟨i,j⟩)) :
    Vertex K P (d.summand i) ∧ (s i).p j = localize P (d.p i) := by
  have hn : InNorm ((s i).p j) := (c.projective ((s i).prim j).idem).mp hp
  obtain ⟨hv,he⟩ := vertex_of_projector (d.prim i) ((s i).inside j)
    ((s i).prim j).idem ((s i).prim j).nonzero hn
  exact ⟨(d.vertex_iff P i).mpr hv,he.symm⟩

end Actual.Model

end LieVertices

end
end CommutingLifts
