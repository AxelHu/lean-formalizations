module

public import CommutingLifts.LieVerticesSmithNormEmbedding
public import CommutingLifts.LieVerticesSmithRankPerm
public import CommutingLifts.LieVerticesSmithAnyBasis

/-!
# Application to the Dynkin element, starting with p-local norms

The Smith theorem needs the family of local inputs at all primes.
The projective factorization at a fixed prime uses only that one
prime, as in `rankperm`. Both forms of the local input are equivalent.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Dynkin Norms Signs

variable {n : ℕ}

/-- The joint local hypothesis, over the actual localizations of the integers. -/
def LocalNorms (n : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], NormsAt p n

theorem local_iff : LocalNorms n ↔ LocalPowers (lieRep ℤ n) := by
  constructor
  · intro h p hp P hP
    let : Fact p.Prime := ⟨hp⟩
    exact (local_norm_iff p P).mp (h p P hP)
  · intro h p hp P hP
    exact (local_norm_iff p P).mpr (h p hp.out P hP)

theorem smith_of_local (hn : 1 ≤ n) (h : LocalNorms n) :
    (∀ H : Subgroup (Sn n), fixed (sub (lieRep ℤ n) H) =
      LinearMap.range (sub (lieRep ℤ n) H).norm) ∧
    (∀ (X : Type) [Fintype X] [MulAction (Sn n) X] (u : Side),
      Saturated (operator u (plain (Sn n) X) ℤ (element ℤ n)).range) ∧
    (∀ (X : Type) [Fintype X] [MulAction (Sn n) X] (u : Side) (s : Signs (Sn n) X)
      {ι : Type} [Fintype ι] {r : ℕ}
      (b : Basis.SmithNormalForm (operator u s ℤ (element ℤ n)).range ι r),
        Profile u s (element ℤ n) b) :=
  smith_intro hn (local_iff.mp h)

theorem permutation_rank (hn : 1 ≤ n) (h : LocalNorms n)
    (X : Type) [Fintype X] [MulAction (Sn n) X] (u : Side) (K : Type) [Field K] :
    finrank K (operator u (plain (Sn n) X) K (element ℤ n)).range =
      rationalRank u (plain (Sn n) X) (element ℤ n) :=
  unsigned_rank u _ ((smith_of_local hn h).2.1 X u) K

theorem rankperm_of_multiples (h : LocalPowers (lieRep ℤ n))
    (p : ℕ) [Fact p.Prime] (H : Subgroup (Sn n))
    {U : Type} [AddCommGroup U] [Module (Zp p) U]
    (σ : Representation (Zp p) H U) (hb : PPermutation p σ) :
    Factors (sub (lieRep (Zp p) n) H) σ ∧ Factors σ (sub (lieRep (Zp p) n) H) :=
  rankperm p (local_iff.mpr h p) H σ hb

end
end CommutingLifts.LieVertices.Smith
