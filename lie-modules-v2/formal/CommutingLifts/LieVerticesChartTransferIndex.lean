module

public import CommutingLifts.LieVerticesChartTransferStabilizer

/-!
# Invertibility of the index over the local coefficients
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

variable {S G : Type} [CommRing S] [IsLocalRing S] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp : ¬ IsUnit (p : S))

include hp in
/-- The Sylow index is invertible even if the prime ramifies. -/
theorem index_unit (P : Sylow p G) : IsUnit (P.toSubgroup.index : S) := by
  have co := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr P.not_dvd_index
  have h : IsCoprime (p : S) (P.toSubgroup.index : S) := by
    simpa only [map_natCast] using co.isCoprime.map (algebraMap ℤ S)
  obtain ⟨a,b,he⟩ := h
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one he with h₁ | h₂
  · exact (hp (isUnit_of_mul_isUnit_right h₁)).elim
  · exact isUnit_of_mul_isUnit_right h₂

end
end CommutingLifts.LieVertices.ChartTransfer
