module
public import CommutingLifts.LieVerticesEulerValues
public import CommutingLifts.LieVerticesTraceRankActual

/-!
# Norm saturation, the signed Smith theorem and projective factorization without a lifting input
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
namespace Euler

variable {K : Type} [Field K]

open Flags Flags.Partition Flags.Symmetry Dynkin
open scoped Flags.Partition

variable {n p : ℕ} [Fact p.Prime] {P : Subgroup (Sn n)} (g : Sn n)

open Smith Norms Signs

theorem reduced_at (p : ℕ) [Fact p.Prime] (hn : 1 ≤ n) : ReducedAt p n :=
  TraceRank.of_actual hn (fun g => formula g hn)

theorem reduced (hn : 1 ≤ n) : ReducedNorms n :=
  fun q _ => reduced_at q hn

theorem local_norm (p : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    (P : Subgroup (Sn n)) (gp : IsPGroup p P) :
    fixed (sub (lieRep (Zp p) n) P) ≤ LinearMap.range (sub (lieRep (Zp p) n) P).norm :=
  (reduced_at_iff p hn).mp (reduced_at p hn) P gp

theorem smith (hn : 1 ≤ n) :
    (∀ H : Subgroup (Sn n), fixed (sub (lieRep ℤ n) H) =
      LinearMap.range (sub (lieRep ℤ n) H).norm) ∧
    (∀ (X : Type) [Fintype X] [MulAction (Sn n) X] (u : Side),
      Saturated (operator u (plain (Sn n) X) ℤ (element ℤ n)).range) ∧
    (∀ (X : Type) [Fintype X] [MulAction (Sn n) X] (u : Side) (s : Signs (Sn n) X)
      {ι : Type} [Fintype ι] {r : ℕ}
      (b : Basis.SmithNormalForm (operator u s ℤ (element ℤ n)).range ι r),
        Profile u s (element ℤ n) b) :=
  smith_reduced hn (reduced hn)

theorem rankperm {p : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (H : Subgroup (Sn n))
    {U : Type} [AddCommGroup U] [Module (Zp p) U]
    (σ : Representation (Zp p) H U) (hb : PPermutation p σ) :
    Factors (sub (lieRep (Zp p) n) H) σ ∧ Factors σ (sub (lieRep (Zp p) n) H) :=
  rankperm_reduced hn (reduced_at p hn) H σ hb

end Euler

end LieVertices

end
end CommutingLifts
