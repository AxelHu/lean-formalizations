module
public import CommutingLifts.LieVerticesVisibleCopiesDetect
public import CommutingLifts.LieVerticesInducedSupportDirect
public import CommutingLifts.LieVerticesOrbitSpread

/-!
# Ambient module and the actual two induction projectors.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module MulAction
namespace Green
variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    {M : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]

def inducedRep (K : Type) [Field K] (P : Subgroup G) (S : Type)
    [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] : Representation K G (indSpace K P S) where
  toFun g := { toFun := shift g, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    exact congrArg f.val (by rw [inv_one,one_mul] : (1 : G)⁻¹ * g = g)
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.val (by rw [mul_inv_rev,mul_assoc] : (g*h)⁻¹ * x = h⁻¹ * (g⁻¹ * x))

def Ambient (K G M : Type) [Field K] [Group G] (P : Subgroup G) (S : Type)
    [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] := M × (inducedRep K P S).asModule

local notation "I" => indSpace K P S
local notation "J" => inducedRep K P S
local notation "Underlying" => M × Representation.asModule (inducedRep K P S)
local notation "B" => Ambient K G M P S

instance ambientGroup : AddCommGroup B := inferInstanceAs (AddCommGroup Underlying)
instance ambientModule : Module K B := inferInstanceAs (Module K Underlying)
instance ambientAlgebra : Module (MonoidAlgebra K G) B :=
  inferInstanceAs (Module (MonoidAlgebra K G) Underlying)
instance ambientTower : IsScalarTower K (MonoidAlgebra K G) B :=
  inferInstanceAs (IsScalarTower K (MonoidAlgebra K G) Underlying)

def tandem : B ≃ₗ[K] Underlying := LinearEquiv.refl _ _

def east (M : Type) [AddCommGroup M] [Module K M] (u : End K I) : End K (Ambient K G M P S) where
  toFun x := (0,(inducedRep K P S).asModuleEquiv.symm (u ((inducedRep K P S).asModuleEquiv x.2)))
  map_add' x y := Prod.ext (zero_add _).symm
    (map_add ((inducedRep K P S).asModuleEquiv.symm.conj u) x.2 y.2)
  map_smul' r x := Prod.ext (smul_zero _).symm
    (map_smul ((inducedRep K P S).asModuleEquiv.symm.conj u) r x.2)

omit [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] in
theorem east_apply (u : End K I) (v : B) :
    east M u v = (0,(inducedRep K P S).asModuleEquiv.symm (u ((inducedRep K P S).asModuleEquiv v.2))) := rfl

omit [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] in
theorem east_mul (u v : End K I) : east M (u * v) = east M u * east M v := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp,east_apply,east_apply,east_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem north (g : G) (v : B) :
    act K G B g v = (act K G M g v.1,(inducedRep K P S).asModuleEquiv.symm (shift g ((inducedRep K P S).asModuleEquiv v.2))) := by
  apply Prod.ext
  · rfl
  · exact (Representation.asModuleEquiv_symm_map_rho J g ((inducedRep K P S).asModuleEquiv v.2)).symm

end Green

end LieVertices

end
end CommutingLifts
