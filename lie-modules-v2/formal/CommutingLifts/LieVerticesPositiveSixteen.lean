module
public import CommutingLifts.LieVerticesPositiveTally

/-!
# The integral first cohomology on an actual Sylow subgroup of S16
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Higher Higher.PrimeLine
namespace LieLattice

variable {p n : ℕ} [hp : Fact p.Prime]
attribute [local instance] MapLift.tower

open PowerSeries
namespace RankProfile
open Higher.Series

open Flags.Flat.Shift Counting

variable {G : Type} [Group G] [Fintype G]

theorem prime_tally {i : ℕ} (S : Sylow p (Sn (p^i))) (u : ℕ → ℕ) :
    tally p (p^i) S.toSubgroup u =
    ∑ b ∈ range (i+1), (primeRow p i b).2.1 * u b := by
  have hn := Nat.one_le_pow i p hp.out.pos
  obtain ⟨I,fi,Q,h,hc,_,_,_⟩ := integral hn S.isPGroup
  have hb (j) : height p (Q j) ≤ i := by
    apply (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
    exact Nat.le_of_dvd hn (Counting.order_dvd (lift_supported.mpr (h j)) (lift_height p (Q j)))
  rw [← aggregate h hc,by_rank _ _ _ _ hb]
  apply sum_congr rfl
  intro b _
  exact congrArg (fun t : ℕ × ℕ × ℕ => t.2.1 * u b) (prime_row hc h b)

theorem sixteen_rank (S : Sylow 2 (Sn 16)) :
    tally 2 16 S.toSubgroup (count 2) = 16585 := by
  refine (prime_tally (i := 4) S (count 2)).trans ?_
  obtain ⟨_,e4,e3,e2,e1,e0,_⟩ := degree_sixteen
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
    sum_range_zero,e4,e3,e2,e1,e0]
  decide

def sixteen (S : Sylow 2 (Sn 16)) :
    GroupH (Norms.sub (lieRep ℤ 16) S.toSubgroup) 1 ≃ₗ[ℤ] (Fin 16585 → ZMod 2) := by
  rw [← sixteen_rank S]
  exact first_iso (by decide) S.isPGroup

end RankProfile
end LieLattice

end LieVertices

end
end CommutingLifts
