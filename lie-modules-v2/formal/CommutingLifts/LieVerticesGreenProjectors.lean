module
public import CommutingLifts.LieVerticesGreenAmbient

/-!
# Equivariant projectors on the ambient and normalizer inductions.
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

variable (M) (A : InducedCorner.Data K P H S D T) [Fintype D] [DecidableEq D]
    (h : H ≤ NormGroup P)

def full : invariantRing G (End K B) :=
  ⟨east M A.proj, Regular.invariant _ (by
    intro g
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,north,east_apply,east_apply,north]
    simp only [map_zero,LinearEquiv.apply_symm_apply,A.proj_shift]
    rfl)⟩

theorem east_N (u : End K I)
    (hu : ∀ g : NormGroup P, ∀ f, u (shift g.val f) = shift g.val (u f)) :
    east M u ∈ invariantRing (NormGroup P) (End K B) := by
  intro g
  change act K G B g.val * east M u * act K G B g.val⁻¹ = east M u
  have hn : act K G B g.val * east M u = east M u * act K G B g.val := by
    apply LinearMap.ext
    intro v
    rw [mul_apply_eq_comp,mul_apply_eq_comp,north,east_apply,east_apply,north]
    simp only [map_zero,LinearEquiv.apply_symm_apply,hu]
    rfl
  rw [hn,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

def near : invariantRing (NormGroup P) (End K B) :=
  ⟨east M (A.localProj h),east_N M _ (A.localProj_shift h)⟩

theorem full_idem : IsIdempotentElem (full M A) := by
  apply Subtype.ext
  change east M A.proj * east M A.proj = east M A.proj
  rw [← east_mul,A.proj_idempotent.eq]

theorem near_idem : IsIdempotentElem (near M A h) := by
  apply Subtype.ext
  change east M (A.localProj h) * east M (A.localProj h) = east M (A.localProj h)
  rw [← east_mul,(A.localProj_idempotent h).eq]

end Green

end LieVertices

end
end CommutingLifts
