module
public import CommutingLifts.LieVerticesResidualLift

/-!
# Recover the scalar residue already on the smaller symmetry group.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin
namespace Residual

variable {K G M U : Type} [Field K] [Group G] [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]

local notation "A" => MonoidAlgebra K G
open Regular

variable {t p : ℕ} [Fact p.Prime] [CharP K p] [Fintype G]
    {D : Slice K G (Sn t) M ↥(lie K t)} (a : Good p D)

theorem reduce_scalar (D : Slice K G (Sn t) M ↥(lie K t)) (r : K) :
    D.reduce (homothety K G M r) = homothety K (Sn t) (lie K t) r := by
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  apply D.inj_fixed
  rw [D.read,homothety_val,homothety_val,LinearMap.smul_apply,LinearMap.smul_apply,
    one_apply_eq_self,one_apply_eq_self,map_smul]

include a in
theorem from_slice [StablePowers (End K M)] (s : Retract A M U)
    (hi : Indecomposable A U) (hp : Projective A U) : Scalar K G U := by
  refine corner s D.reduce ?_ (reduce_scalar D)
  have hs := s.projector_primitive.mpr hi
  have h := D.primitive a.group a.spreads hs
  let z := asLinear (D.reduce s.projector)
  let r := Retract.ofIdem (h.idem.map (invariantEquiv K (Sn t) (lie K t)).symm)
  have hz : Indecomposable (GroupRing K t) z.range :=
    r.projector_primitive.mp h
  have ht := (D.trace_iff a.group a.spreads a.invertible hs).mpr
    (s.projector_projective.mpr hp)
  let _ := lie_finite K t
  let _ : Module.Finite K z.range := Module.Finite.of_injective
    (z.range.subtype.restrictScalars K) (Submodule.injective_subtype _)
  have st : IsScalarTower K (GroupRing K t) z.range :=
    ⟨fun a g x => Subtype.ext (smul_assoc a g x.val)⟩
  exact @symmetric K _ t ↥z.range _ _ _ st _ p _ _ hz (r.projector_projective.mp ht)

end Residual

end LieVertices

end
end CommutingLifts
