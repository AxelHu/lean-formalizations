module
public import CommutingLifts.LieVerticesGreenCosets

/-!
# Recovering the entire second projection from its coset projectors.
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

local notation "I" => indSpace K P S
local notation "J" => inducedRep K P S
local notation "B" => Ambient K G M P S

def eastMap (M : Type) [AddCommGroup M] [Module K M] :
    End K I →+ End K (Ambient K G M P S) where
  toFun := east M
  map_zero' := by
    apply LinearMap.ext
    intro v
    rw [east_apply,LinearMap.zero_apply,map_zero]
    rfl
  map_add' u v := by
    apply LinearMap.ext
    intro w
    rw [LinearMap.add_apply,east_apply,east_apply,east_apply,LinearMap.add_apply,map_add]
    exact Prod.ext (zero_add _).symm rfl

variable [Fintype G]

theorem pick_total (K S : Type) [Field K] (P : Subgroup G)
    [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S] [IsScalarTower K (MonoidAlgebra K P) S] :
    ∑ q : G ⧸ P, pick K S q = 1 := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.sum_apply]
  apply Subtype.ext
  rw [Submodule.coe_sum]
  funext g
  rw [Finset.sum_apply]
  simp only [pick_apply,sum_ite_eq,mem_univ,ite_true]
  rfl

omit [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] in
theorem east_total (M : Type) [AddCommGroup M] [Module K M] (u : End K I) :
    ∑ q : G ⧸ P, east M (pick K S q) * east M u = east M u := by
  rw [← sum_mul]
  change (∑ q : G ⧸ P, eastMap M (pick K S q)) * east M u = _
  rw [← map_sum,pick_total]
  change east M (1 : End K I) * east M u = _
  rw [← east_mul,one_mul]

end Green

end LieVertices

end
end CommutingLifts
