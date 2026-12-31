module

public import CommutingLifts.LieVerticesTraceRankComparison
public import CommutingLifts.LieVerticesTraceRankEquivariant

/-!
# The restriction used in the mark table and the actual Dynkin representation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

open Actual Smith

variable (K : Type) [Field K] (n : ℕ)

theorem same_ideal : ideal (element K n) = (lie K n).restrictScalars K := by
  have h : element K n = omegaElement K n := agrees K _ _
  rw [h]
  exact right_image K n

/-- The two realizations of the Lie module have the same vectors.
The map is literally the identity on group-ring coefficients. -/
def lieIso : ideal (element K n) ≃ₗ[K] lie K n where
  toFun x := ⟨x.val,show x.val ∈ (lie K n).restrictScalars K from
    (same_ideal K n) ▸ x.property⟩
  invFun x := ⟨x.val,by
    rw [same_ideal]
    exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lieIso_move (g : Sn n) (x : ideal (element K n)) :
    lieIso K n (lieRep K n g x) = acting K (Sn n) (lie K n) g (lieIso K n x) := by
  apply Subtype.ext
  rfl

variable {n} (P : Subgroup (Sn n))

theorem lie_rank :
    finrank K (LinearMap.range (acting K P (Restriction.restrict K P (lie K n))).norm) =
      finrank K (LinearMap.range (sub (lieRep K n) P).norm) := by
  rw [restriction_rank P (Restriction.canonical K P (lie K n))]
  exact (rangeIso (ρ := sub (lieRep K n) P)
    (σ := sub (acting K (Sn n) (lie K n)) P) (lieIso K n)
    (fun g x => lieIso_move K n g.val x)).finrank_eq.symm

end
end CommutingLifts.LieVertices.TraceRank
