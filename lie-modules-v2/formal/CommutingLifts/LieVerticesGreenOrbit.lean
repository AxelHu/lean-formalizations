module
public import CommutingLifts.LieVerticesGreenOnce
public import CommutingLifts.LieVerticesSmallConjugate
public import CommutingLifts.LieVerticesCountingLaw

/-!
# The vertex class detected by a primitive global projector.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual MulAction Counting
namespace Green
variable {G A : Type} [Group G] [Fintype G] [Ring A] [MulSemiringAction G A]
    {P Q : Subgroup G} {x : invariantRing G A}

theorem vertex_class [StablePowers A] (hx : Primitive x) (hp : AtVertex P x) :
    AtVertex Q x ↔ Conjugate P Q := by
  constructor
  · intro hq
    obtain ⟨q,h⟩ : ∃ q : G ⧸ P, q ∈ fixedPoints Q (G ⧸ P) := by
      by_contra! h
      exact hq.nonzero hx.idem (killed_transfer P h hp.1)
    have hc := coset_conjugate q
    have ha := (fixed_iff q).mp h
    have hq' := Subgroup.eq_of_le_of_card_ge ha
      (hc.card.trans (Small.vertex_card_eq hx.idem hp hq)).le
    exact hq'.symm ▸ hc
  · intro h
    obtain ⟨g,hg⟩ := h.symm
    exact Small.vertex_conjugate g hg hx hp

variable {K U : Type} [Field K] [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U] [FiniteDimensional K U]

theorem vertex_orbit (hi : Indecomposable (MonoidAlgebra K G) U) (hv : Vertex K P U) :
    Vertex K Q U ↔ Conjugate P Q := by
  let : StablePowers (End K U) := StablePowers.finite_dimension K _
  let s : Retract (MonoidAlgebra K G) U U := ⟨LinearMap.id,LinearMap.id,fun _ => rfl⟩
  exact (s.vertex hi Q).trans (vertex_class (s.projector_primitive.mpr hi) ((s.vertex hi P).mp hv))

end Green

end LieVertices

end
end CommutingLifts
