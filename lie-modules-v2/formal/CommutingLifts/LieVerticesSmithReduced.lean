module

public import CommutingLifts.LieVerticesSmithStableLetters

/-!
# Reduced inputs for both applications

The only local norm checks left are at primes dividing n and on
p-subgroups with no common fixed letter. No dual checks are needed.
These subgroups may have nontrivial point stabilizers.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Dynkin Norms Signs

variable {n : ℕ} (p : ℕ) [Fact p.Prime]

/-- Outside this family the norm statement has a direct proof. -/
def ReducedAt (n : ℕ) : Prop :=
  p ∣ n → ∀ P : Subgroup (Sn n), IsPGroup p P →
    (¬ ∃ a : Letter n, ∀ g : P, g.val a = a) →
      fixed (sub (lieRep (Zp p) n) P) ≤ LinearMap.range (sub (lieRep (Zp p) n) P).norm

theorem reduced_at_iff (hn : 1 ≤ n) : ReducedAt p n ↔ NormsAt p n := by
  constructor
  · intro h P hP
    by_cases hd : p ∣ n
    · by_cases hf : ∃ a : Letter n, ∀ g : P, g.val a = a
      · obtain ⟨a,ha⟩ := hf
        refine (local_norm_iff p P).mpr ?_
        intro x hx
        exact ⟨1,(Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_dvd_one,
          by rw [one_smul]; exact fixed_letter P hn a ha hx⟩
      exact h hd P hP hf
    refine (local_norm_iff p P).mpr ?_
    intro x hx
    exact ⟨n,mt Int.natCast_dvd_natCast.mp hd,n_norm P hn hx⟩
  · exact fun h _ P hP _ => h P hP

variable {p}

def ReducedNorms (n : ℕ) : Prop := ∀ (q : ℕ) [Fact q.Prime], ReducedAt q n

theorem reduced_iff (hn : 1 ≤ n) : ReducedNorms n ↔ LocalNorms n :=
  ⟨fun h q _ => (reduced_at_iff q hn).mp (h q),
    fun h q _ => (reduced_at_iff q hn).mpr (h q)⟩

theorem smith_reduced (hn : 1 ≤ n) (h : ReducedNorms n) :
    (∀ H : Subgroup (Sn n), fixed (sub (lieRep ℤ n) H) =
      LinearMap.range (sub (lieRep ℤ n) H).norm) ∧
    (∀ (X : Type) [Fintype X] [MulAction (Sn n) X] (u : Side),
      Saturated (operator u (plain (Sn n) X) ℤ (element ℤ n)).range) ∧
    (∀ (X : Type) [Fintype X] [MulAction (Sn n) X] (u : Side) (s : Signs (Sn n) X)
      {ι : Type} [Fintype ι] {r : ℕ}
      (b : Basis.SmithNormalForm (operator u s ℤ (element ℤ n)).range ι r),
        Profile u s (element ℤ n) b) :=
  smith_of_local hn ((reduced_iff hn).mp h)

theorem rankperm_reduced (hn : 1 ≤ n) (h : ReducedAt p n) (H : Subgroup (Sn n))
    {U : Type} [AddCommGroup U] [Module (Zp p) U]
    (σ : Representation (Zp p) H U) (hb : PPermutation p σ) :
    Factors (sub (lieRep (Zp p) n) H) σ ∧ Factors σ (sub (lieRep (Zp p) n) H) :=
  rankperm p ((reduced_at_iff p hn).mp h) H σ hb

end
end CommutingLifts.LieVertices.Smith
