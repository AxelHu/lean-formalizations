module
public import CommutingLifts.LieVerticesAllRanks
public import CommutingLifts.LieVerticesGreenRoom

/-!
# An isomorphic representative of a label yields a retract with the same projector.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Green

variable {K G M T : Type} [Field K] [Group G]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup T] [Module (MonoidAlgebra K G) T]

theorem transfer_label (e : invariantRing G (End K M)) (he : IsIdempotentElem e)
    (hi : Indecomposable (MonoidAlgebra K G) (asLinear e).range)
    (hp : Projective (MonoidAlgebra K G) (asLinear e).range)
    (h : Nonempty ((asLinear e).range ≃ₗ[MonoidAlgebra K G] T)) :
    ∃ r : Retract (MonoidAlgebra K G) M T, Same e r.projector ∧
      Indecomposable (MonoidAlgebra K G) T ∧ Projective (MonoidAlgebra K G) T := by
  obtain ⟨f⟩ := h
  let z : Retract (MonoidAlgebra K G) M (asLinear e).range :=
    Retract.ofIdem (he.map (invariantEquiv K G M).symm)
  let r : Retract (MonoidAlgebra K G) M T :=
    ⟨z.i.comp f.symm.toLinearMap,f.toLinearMap.comp z.r,fun x => by
      change f (z.r (z.i (f.symm x))) = x
      rw [z.left,f.apply_symm_apply]⟩
  have eq : r.projector = z.projector := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change z.i (f.symm (f (z.r x))) = z.i (z.r x)
    rw [f.symm_apply_apply]
  let : Projective (MonoidAlgebra K G) (asLinear e).range := hp
  exact ⟨r,(z.projector_same r).mpr ⟨f⟩,
    r.projector_primitive.mp (eq.symm ▸ z.projector_primitive.mpr hi),
    Projective.of_split f.symm.toLinearMap f.toLinearMap
      (LinearMap.ext fun x => f.apply_symm_apply x)⟩

end Green

end LieVertices

end
end CommutingLifts
