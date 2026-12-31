module
public import CommutingLifts.LieVerticesCapSign

/-!
# Actual restriction and its functoriality on group-algebra retracts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction MulAction Actual

namespace Actual.Restriction
variable {K G U V A B : Type} [Field K] [Group G] {P : Subgroup G}
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup A] [Module K A] [Module (MonoidAlgebra K P) A]
    [IsScalarTower K (MonoidAlgebra K P) A]
    [AddCommGroup B] [Module K B] [Module (MonoidAlgebra K P) B]
    [IsScalarTower K (MonoidAlgebra K P) B]

abbrev underlying (K : Type) [Field K] (P : Subgroup G) (U : Type)
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U] : Representation K P U :=
  (act K G U).comp P.subtype

abbrev restrict (K : Type) [Field K] (P : Subgroup G) (U : Type)
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U] :=
  (underlying K P U).asModule

def canonical (K : Type) [Field K] (P : Subgroup G) (U : Type)
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U] :
    Restriction K P U (restrict K P U) :=
  ⟨(underlying K P U).asModuleEquiv,Source.equiv_apply K _⟩

variable (c : Restriction K P U A) (d : Restriction K P V B)

def takeMap (f : U →ₗ[MonoidAlgebra K G] V) : A →ₗ[MonoidAlgebra K P] B :=
  let l := d.iso.symm.toLinearMap.comp ((f.restrictScalars K).comp c.iso.toLinearMap)
  { l.toAddMonoidHom with
    map_smul' := linear_of_generators l (by
      intro g x
      change d.iso.symm (f (c.iso (MonoidAlgebra.of K P g • x))) = _
      rw [c.equivariant,map_smul,d.back]
      rfl) }

def take (r : Retract (MonoidAlgebra K G) U V) : Retract (MonoidAlgebra K P) A B where
  i := d.takeMap c r.i
  r := c.takeMap d r.r
  left x := by
    change d.iso.symm (r.r (c.iso (c.iso.symm (r.i (d.iso x))))) = x
    rw [LinearEquiv.apply_symm_apply,r.left,LinearEquiv.symm_apply_apply]

end Actual.Restriction

end LieVertices

end
end CommutingLifts
