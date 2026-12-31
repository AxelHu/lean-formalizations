module
public import CommutingLifts.LieVerticesIntegralLieLevel

/-!
# Cyclic Lie characters have exactly the same signs as the affine sources.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Dynkin
open Flags Flags.Symmetry Flags.Partition Flags.Flat.Shift
open scoped Flags.Partition
open Counting Norms Smith OrbitRank
namespace LieLattice

variable {n p : ℕ} [hp : Fact p.Prime] {T : Subgroup (Sn n)} {P : Subgroup T}
    (s : Supported P (Letter n) p) (hn : 1 ≤ n)

include s hn

theorem rational_lie (g : P) :
    LinearMap.trace ℚ _ (((lieRep ℚ n).comp (into P)) g) =
      (-1 : ℚ) ^ (height p (Subgroup.zpowers g) : ℤ) *
        level (up P (Setoid (Letter n)) (ZMod p)) (Subgroup.zpowers g) := by
  rw [level_lie s hn]
  change LinearMap.trace ℚ _ (lieRep ℚ n (into P g)) = _
  by_cases hg : g = 1
  · rw [hg, map_one, TraceRank.trace_one hn, Flat.Shift.height, Nat.card_zpowers, orderOf_one,
      Nat.log_one_right, localSize_zero, Nat.cast_zero, zpow_zero, one_mul]
  have h : into P g ≠ 1 := fun h' => hg (Subtype.ext (Subtype.ext h'))
  have hf : ∀ x : Letter n, (into P g) x ≠ x := fun x hx => hg (s.2.2 g x hx)
  have ho : orderOf (into P g) = p :=
    orderOf_eq_prime (by rw [← map_pow, s.2.1, map_one]) h
  have gp : IsPGroup p (Subgroup.zpowers (into P g)) := IsPGroup.of_card (n := 1)
    (by rw [Nat.card_zpowers, ho, pow_one])
  have h1 : height p (Subgroup.zpowers g) = 1 := by
    rw [Flat.Shift.height, Nat.card_zpowers, orderOf_eq_prime (s.2.1 g) hg]
    simpa only [pow_one] using Nat.log_pow hp.out.one_lt 1
  rw [← TraceRank.trace_actual]
  change Euler.character (into P g) = _
  rw [Euler.formula _ hn gp, ite_eq_right h, ite_eq_left (And.intro ho hf), h1,
    Nat.cast_one, zpow_one, neg_one_mul]

end LieLattice

end LieVertices

end
end CommutingLifts
