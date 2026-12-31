module
public import CommutingLifts.LieVerticesGreenApply
public import CommutingLifts.LieVerticesCapRestrict

/-!
# Decompose a chosen idempotent using any decomposition of its summand.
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

variable (r : Retract (MonoidAlgebra K G) M U)
    {ι : Type} [Fintype ι] (d : Parts K G U ι)

def enlarge : Decomposition r.projector ι where
  p i := (r.comp (d.summandRet i)).projector
  prim i := (r.comp (d.summandRet i)).projector_primitive.mpr (d.indecomp i)
  orthogonal i j h := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change r.i ((d.summandRet i).proj (r.r (r.i ((d.summandRet j).proj (r.r x))))) = 0
    rw [r.left]
    change r.i ((d.p i * d.p j).val (r.r x)) = 0
    rw [d.orthogonal i j h]
    exact map_zero r.i
  total := by
    apply Subtype.ext
    change (invariantRing G (End K M)).subtype (∑ i, (r.comp (d.summandRet i)).projector) = _
    rw [map_sum]
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    change ∑ i, r.i ((d.p i).val (r.r x)) = r.i (r.r x)
    rw [← map_sum]
    have q := congrArg (invariantRing G (End K U)).subtype d.total
    rw [map_sum] at q
    exact congrArg r.i ((LinearMap.sum_apply _ _ _).symm.trans (LinearMap.congr_fun q (r.r x)))

end Green

end LieVertices

end
end CommutingLifts
