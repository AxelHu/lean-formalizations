module

public import CommutingLifts.LieVerticesTraceRankMarks

/-!
# The norm rank is invariant under a linear change of module coordinates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

variable {K G M N : Type} [Field K] [Group G] [Fintype G]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {ρ : Representation K G M} {σ : Representation K G N} (e : M ≃ₗ[K] N)
    (he : ∀ g x, e (ρ g x) = σ g (e x))

include he in
theorem norm_move (x : M) : e (ρ.norm x) = σ.norm (e x) := by
  rw [norm_apply,norm_apply,map_sum]
  exact sum_congr rfl fun g _ => he g x

def rangeIso : LinearMap.range ρ.norm ≃ₗ[K] LinearMap.range σ.norm := by
  let j := (e.toLinearMap.comp (LinearMap.range ρ.norm).subtype).codRestrict
    (LinearMap.range σ.norm) (by
      intro x
      obtain ⟨y,hy⟩ := x.property
      exact ⟨e y,(norm_move e he y).symm.trans (congrArg e hy)⟩)
  apply LinearEquiv.ofBijective j
  constructor
  · exact fun _ _ h => Subtype.ext (e.injective
      (congrArg (fun v : LinearMap.range σ.norm => v.val) h))
  intro z
  obtain ⟨v,hv⟩ := z.property
  obtain ⟨x,rfl⟩ := e.surjective v
  exact ⟨⟨ρ.norm x,x,rfl⟩,Subtype.ext ((norm_move e he x).trans hv)⟩

open Actual

variable {S U : Type} [Group S] [AddCommGroup U] [Module K U]
    [Module (MonoidAlgebra K S) U] [IsScalarTower K (MonoidAlgebra K S) U]
    (P : Subgroup S) [Fintype P] [Module (MonoidAlgebra K P) M]
    [IsScalarTower K (MonoidAlgebra K P) M]

theorem restriction_rank (r : Restriction K P U M) :
    finrank K (LinearMap.range (acting K P M).norm) =
      finrank K (LinearMap.range (sub (acting K S U) P).norm) :=
  (rangeIso (ρ := acting K P M) (σ := sub (acting K S U) P) r.iso r.equivariant).finrank_eq

end
end CommutingLifts.LieVertices.TraceRank
