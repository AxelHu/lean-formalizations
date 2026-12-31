module
public import CommutingLifts.LieVerticesGreenLarger

/-!
# A range model gives a retract with exactly the original projector.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual MulAction
namespace Green

variable {K G M U V : Type} [Field K] [Group G]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]


theorem recognized (e : invariantRing G (End K M)) (he : IsIdempotentElem e)
    (v : e.val.range ≃ₗ[K] U)
    (hv : ∀ (g : G) (x y : e.val.range), y.val = act K G M g x.val →
        v y = act K G U g (v x)) :
    ∃ r : Retract (MonoidAlgebra K G) M U, r.projector = e := by
  let a := e.val.range.subtype.comp v.symm.toLinearMap
  let b := v.toLinearMap.comp e.val.rangeRestrict
  have ha : ∀ (g : G) x, a (act K G U g x) = act K G M g (a x) := by
    intro g x
    have h : act K G M g (a x) ∈ e.val.range := by
      obtain ⟨y,hy⟩ := (v.symm x).property
      refine ⟨act K G M g y,?_⟩
      change (asLinear e) (MonoidAlgebra.of K G g • y) = _
      rw [map_smul]
      exact congrArg (act K G M g) hy
    let z : e.val.range := ⟨act K G M g (a x),h⟩
    have hz := hv g (v.symm x) z rfl
    rw [v.apply_symm_apply] at hz
    exact congrArg Subtype.val ((congrArg v.symm hz.symm).trans (v.symm_apply_apply z))
  have hb : ∀ (g : G) x, b (act K G M g x) = act K G U g (b x) :=
    fun g x => hv g _ _ (map_smul (asLinear e) (MonoidAlgebra.of K G g) x)
  let i : U →ₗ[MonoidAlgebra K G] M := { a.toAddMonoidHom with
    map_smul' := linear_of_generators a ha }
  let j : M →ₗ[MonoidAlgebra K G] U := { b.toAddMonoidHom with
    map_smul' := linear_of_generators b hb }
  have h : ∀ x, j (i x) = x := by
    intro x
    refine Eq.trans (congrArg v ?_) (v.apply_symm_apply x)
    apply Subtype.ext
    change e.val (v.symm x).val = (v.symm x).val
    obtain ⟨y,hy⟩ := (v.symm x).property
    rw [← hy]
    exact LinearMap.congr_fun (congrArg Subtype.val he.eq) y
  refine ⟨⟨i,j,h⟩,Subtype.ext ?_⟩
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val (v.symm_apply_apply (e.val.rangeRestrict x))

end Green

end LieVertices

end
end CommutingLifts
