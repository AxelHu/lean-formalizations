module

public import CommutingLifts.LieVerticesTraceRankReduction
public import Mathlib.LinearAlgebra.Trace

/-!
# Norm trace from the inclusion and corestriction of the image
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

open LinearMap

variable {K G M : Type} [Field K] [Group G] [Fintype G] [AddCommGroup M] [Module K M]
    (ρ : Representation K G M)

/-- The reversed product is scalar even without inverting the group order. -/
theorem norm_reversed :
    ρ.norm.rangeRestrict.comp (range ρ.norm).subtype =
      (Nat.card G : K) • (LinearMap.id : range ρ.norm →ₗ[K] range ρ.norm) := by
  apply LinearMap.ext
  intro x
  have hx : x.val ∈ fixed ρ := by
    obtain ⟨u,hu⟩ := x.property
    rw [← hu]
    exact Smith.norm_fixed ρ u
  apply Subtype.ext
  change ρ.norm x.val = (Nat.card G : K) • x.val
  rw [norm_apply]
  simp only [show ∀ g, ρ g x.val = x.val from hx,sum_const,card_univ,
    Nat.cast_smul_eq_nsmul,Nat.card_eq_fintype_card]

theorem norm_trace [FiniteDimensional K M] :
    trace K M ρ.norm = (Nat.card G : K) * (finrank K (range ρ.norm) : K) := by
  have he : ρ.norm = (range ρ.norm).subtype.comp ρ.norm.rangeRestrict := rfl
  conv_lhs => arg 2; rw [he]
  rw [trace_comp_comm',norm_reversed,map_smul,trace_id,smul_eq_mul]

theorem sum_trace [FiniteDimensional K M] :
    ∑ g : G, trace K M (ρ g) = (Nat.card G : K) * (finrank K (range ρ.norm) : K) := by
  rw [← map_sum]
  exact norm_trace ρ

open Smith

theorem trace_one {n : ℕ} (hn : 1 ≤ n) :
    trace ℚ _ (lieRep ℚ n 1) = ((n-1).factorial : ℚ) := by
  have he : element ℚ n = omegaElement ℚ n := agrees ℚ _ _
  have hd : finrank ℚ (ideal (element ℚ n)) = (n-1).factorial := by
    rw [he]
    exact right_rank ℚ hn
  rw [map_one,LinearMap.trace_one,hd]

end
end CommutingLifts.LieVertices.TraceRank
