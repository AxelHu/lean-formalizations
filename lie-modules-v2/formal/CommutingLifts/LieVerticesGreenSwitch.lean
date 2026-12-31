module
public import CommutingLifts.LieVerticesGreenTraceAcross
public import CommutingLifts.LieVerticesGreenCarried

/-!
# Relative sources and the change of ambient endomorphism ring.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual MulAction
namespace Green

variable {K G M U : Type} [Field K] [Group G] {H : Subgroup G}
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K H) U]
    [IsScalarTower K (MonoidAlgebra K H) U]
    (c : Restriction K H M U)

local notation "Φ" => fixedTransport H c.iso.conjRingEquiv c.end_action

def switch (e : invariantRing H (End K U)) : e.val.range ≃ₗ[K] (Φ e).val.range where
  toFun x := ⟨c.iso x.val,by
    obtain ⟨y,hy⟩ := x.property
    refine ⟨c.iso y,?_⟩
    change c.iso (e.val (c.iso.symm (c.iso y))) = _
    rw [c.iso.symm_apply_apply,hy]⟩
  invFun x := ⟨c.iso.symm x.val,by
    obtain ⟨y,hy⟩ := x.property
    refine ⟨c.iso.symm y,?_⟩
    rw [← hy]
    exact (c.iso.symm_apply_apply _).symm⟩
  left_inv x := Subtype.ext (c.iso.symm_apply_apply _)
  right_inv x := Subtype.ext (c.iso.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add c.iso _ _)
  map_smul' a x := Subtype.ext (map_smul c.iso _ _)

variable {V : Type} [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K H) V]
    [IsScalarTower K (MonoidAlgebra K H) V]

include c in
theorem on_subgroup (f : invariantRing H (End K M)) (hf : IsIdempotentElem f)
    (v : f.val.range ≃ₗ[K] V)
    (hv : ∀ (g : H) (x y : f.val.range), y.val = act K G M g.val x.val →
      v y = act K H V g (v x)) :
    ∃ r : Retract (MonoidAlgebra K H) U V, Φ r.projector = f := by
  obtain ⟨e,rfl⟩ := (Φ).surjective f
  have he : IsIdempotentElem e := (Φ).injective ((map_mul (Φ) e e).trans hf.eq)
  obtain ⟨r,hr⟩ := recognized e he ((switch c e).trans v) (by
    intro g x y hy
    apply hv g (switch c e x) (switch c e y)
    exact (congrArg c.iso hy).trans (c.equivariant g x.val))
  exact ⟨r,congrArg (Φ) hr⟩

variable {Z : Type} [AddCommGroup Z] [Module K Z] [Module (MonoidAlgebra K G) Z]
    [IsScalarTower K (MonoidAlgebra K G) Z]
theorem take_projection (d : Restriction K H Z V) (s : Retract (MonoidAlgebra K G) M Z) :
    Φ (c.take d s).projector = restrict H s.projector := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change c.iso (c.iso.symm (s.i (d.iso (d.iso.symm (s.r (c.iso (c.iso.symm x))))))) = _
  rw [c.iso.apply_symm_apply,c.iso.apply_symm_apply,d.iso.apply_symm_apply]
  rfl

end Green

end LieVertices

end
end CommutingLifts
