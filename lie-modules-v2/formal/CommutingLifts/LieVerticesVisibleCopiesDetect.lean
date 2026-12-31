module

public import CommutingLifts.LieVerticesVisibleCopiesRetract
public import CommutingLifts.LieVerticesCapRestrict

/-!
# Detection of normalizer idempotents supported on copies of a full-vertex module
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Green
noncomputable section

open Actual Finset MulAction Module
open scoped Classical

variable (K : Type) [Field K] {G M S ι : Type} [Group G] (P : Subgroup G)
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    (f : invariantRing (N P) (End K M)) (hf : IsIdempotentElem f)
    (e : f.val.range ≃ₗ[K] (ι → S))
    (he : ∀ (g : P) (x y : f.val.range), y.val = MonoidAlgebra.of K G g.val • x.val →
      ∀ i, e y i = MonoidAlgebra.of K P g • e x i)
variable [IsScalarTower K (MonoidAlgebra K P) S]
    [Fintype G] [Fintype ι] [FiniteDimensional K M]

include hf he in
/-- The proof works with any realization of restriction to P. -/
theorem detect_copies_with {U : Type} [AddCommGroup U] [Module K U]
    [Module (MonoidAlgebra K P) U] [IsScalarTower K (MonoidAlgebra K P) U]
    (c : Restriction K P M U) (hi : Indecomposable (MonoidAlgebra K P) S)
    (hv : Vertex K (⊤ : Subgroup P) S) :
    Detect (normal P) f := by
  let : FiniteDimensional K U := Module.Finite.of_injective c.iso.toLinearMap c.iso.injective
  let : StablePowers (End K U) := StablePowers.finite_dimension K _
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  let s := copiesRetract K P f hf e he c
  let d := copyDecomposition s hi
  let ψ := fixedTransport P c.iso.conjRingEquiv c.end_action
  have hψ : ψ s.projector = down P f := copiesRetract_transport K P f hf e he c
  have hb : Inside (ψ s.projector) (down P f) := by
    rw [hψ]
    exact ⟨(hf.map (down P)).eq, (hf.map (down P)).eq⟩
  refine at_normalizer P hb (d.map ψ) (fun i => ?_)
  exact br_ne_of_full_vertex P c.iso.conjRingEquiv c.end_action
    (d.prim i).idem (copyAt_vertex s hi hv i)

include hf he in
/-- Suppose the image of f restricts to a finite power of an indecomposable module
of vertex P. Every nonzero idempotent under f then has nonzero normalizer Brauer image. -/
theorem detect_copies (hi : Indecomposable (MonoidAlgebra K P) S)
    (hv : Vertex K (⊤ : Subgroup P) S) : Detect (normal P) f :=
  detect_copies_with K P f hf e he (Restriction.canonical K P M) hi hv

end
end CommutingLifts.LieVertices.Green
