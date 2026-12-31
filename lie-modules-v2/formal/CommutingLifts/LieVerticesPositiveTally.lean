module
public import CommutingLifts.LieVerticesPositiveParts

/-!
# Class counts and rank counts for integral group cohomology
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

open Flags.Flat.Shift Counting Flags.Partition
variable {T : Subgroup (Sn n)} {I : Type} [Fintype I]
    {Q : I → Subgroup T} (h : ∀ i, Supported (Q i) (Letter n) p)

def series_iso (hn : 1 ≤ n) (ht : IsPGroup p T) (s : ℕ) :
    GroupH (Norms.sub (lieRep ℤ n) T) (s+1) ≃ₗ[ℤ]
      (Fin (tally p n T (fun b => copies p b s)) → ZMod p) := by
  apply Classical.choice
  obtain ⟨I,fi,Q,h,hc,_,D,_⟩ := integral hn ht
  rw [← aggregate h hc]
  exact ⟨by_source h hn ht D s⟩

def first_iso (hn : 1 ≤ n) (ht : IsPGroup p T) :
    GroupH (Norms.sub (lieRep ℤ n) T) 1 ≃ₗ[ℤ] (Fin (tally p n T (count p)) → ZMod p) := by
  have he : count p = (fun b => copies p b 0) := funext fun b => (full p b).2.symm
  rw [he]
  exact series_iso hn ht 0

omit [Fact p.Prime] in
theorem by_rank (p m : ℕ) (Q : I → Subgroup T) (u : ℕ → ℕ)
    (hb : ∀ i, height p (Q i) ≤ m) :
    ∑ i, u (height p (Q i)) =
    ∑ b ∈ range (m+1), copiesAt p Q b * u b := by
  have e (b : ℕ) : copiesAt p Q b * u b = ∑ i, if height p (Q i) = b then u b else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,copiesAt]
  rw [sum_congr rfl (fun b _ => e b),sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (hb i)))]

omit [Fintype I] in
include h in
theorem bound (hn : 1 ≤ n) (i : I) : height p (Q i) ≤ n.factorization p :=
  (hp.out.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp
    (Counting.order_dvd (lift_supported.mpr (h i)) (lift_height p (Q i)))

theorem digit_tally (hn : 1 ≤ n) (S : Sylow p (Sn n)) (u : ℕ → ℕ) :
    tally p n S.toSubgroup u =
    ∑ b ∈ range (n.factorization p + 1), (digitRow p n b).2.1 * u b := by
  obtain ⟨I,fi,Q,h,hc,_,_,_⟩ := integral hn S.isPGroup
  rw [← aggregate h hc,by_rank _ _ _ _ (bound h hn)]
  apply sum_congr rfl
  intro b _
  exact congrArg (fun t : ℕ × ℕ × ℕ => t.2.1 * u b) (digit_row hn hc h b)

end RankProfile
end LieLattice

end LieVertices

end
end CommutingLifts
