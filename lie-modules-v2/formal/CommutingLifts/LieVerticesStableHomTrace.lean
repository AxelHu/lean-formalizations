module
public import CommutingLifts.LieVerticesStableHomIdeal

/-!
# The relative trace image is the image of the dual operator under the evaluation map.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module MonoidAlgebra Smith Norms
namespace StableHom

variable {R G M V : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (ρ : Representation R G M)
variable (w : A R G)
variable [Fintype G]

theorem transfer_right (a : M →ₗ[R] A R G) :
    transfer ρ (action w) ((right w).rangeRestrict.comp a) =
      multiply ρ w (transfer ρ (regular R G) a) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (ideal w).subtype ((transfer ρ (action w) _).val x) =
    right w ((transfer ρ (regular R G) a).val x)
  rw [transfer_apply,transfer_apply,map_sum,map_sum]
  refine sum_congr rfl fun g _ => ?_
  exact (right_commutes w g _).symm

theorem access_full (f : Dual R M) :
    access ρ w (transfer ρ (action w) ((right w).rangeRestrict.comp (seed f))) =
      (ρ.asAlgebraHom w).dualMap f := by
  rw [transfer_right,access_multiply]
  exact congrArg (ρ.asAlgebraHom w).dualMap (read_full ρ f)

theorem trace_iff [Projective R M] (a : maps ρ (action w)) :
    a ∈ Norms.image (ρ.linHom (action w)) ↔
      access ρ w a ∈ (ρ.asAlgebraHom w).dualMap.range := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨v,rfl⟩ := Module.projective_lifting_property _
      u (LinearMap.surjective_rangeRestrict (right w))
    have ht : transfer ρ (action w) ((right w).rangeRestrict.comp v) = a := Subtype.ext hu
    rw [← ht,transfer_right,access_multiply]
    exact LinearMap.mem_range_self _ _
  · rintro ⟨f,hf⟩
    exact ⟨_,congrArg Subtype.val
      (access_injective ρ w ((access_full ρ w f).trans hf))⟩

end StableHom

end LieVertices

end
end CommutingLifts
