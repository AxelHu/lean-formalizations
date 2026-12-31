module
public import CommutingLifts.LieVerticesLadderSeries
public import CommutingLifts.LieVerticesFirstPrimePower

/-!
# Integral first cohomology for all Young subgroups and the full symmetric group.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Smith Dynkin
namespace LieLattice

variable {n p : ℕ} {D : Type}

def first (hn : 1 ≤ n) (H : Subgroup (Sn n)) :
    GroupH (Norms.sub (lieRep ℤ n) H) 1 ≃ₗ[ℤ]
      SumAt (fun q => finrank (ZMod q) (fixedSub (Norms.sub (lieRep (ZMod q) n) H)) -
        finrank ℚ (fixedSub (Norms.sub (lieRep ℚ n) H))) :=
  first_subgroup hn H (squarefree hn H 0)

def young [Fintype D] [DecidableEq D] (hn : 1 ≤ n)
    (f : Letter n → D) (a : D → ℕ) (ha : ∀ d, #{i : Letter n | f i = d} = a d) :
    GroupH (Norms.sub (lieRep ℤ n) (Young.subgroup f)) 1 ≃ₗ[ℤ] SumAt (youngFormula a n) :=
  young_of_exponent hn f a ha (squarefree hn (Young.subgroup f) 0)

theorem composition [Fintype D] [DecidableEq D] (hn : 1 ≤ n) (a : D → ℕ) (h : ∑ d, a d = n) :
    ∃ f : Letter n → D, (∀ d, #{i : Letter n | f i = d} = a d) ∧
      Nonempty (GroupH (Norms.sub (lieRep ℤ n) (Young.subgroup f)) 1 ≃ₗ[ℤ]
        SumAt (youngFormula a n)) := by
  obtain ⟨f,hf⟩ := Young.realize_composition a h
  exact ⟨f,hf,⟨young hn f a hf⟩⟩

def symmetric (hn : 1 ≤ n) :
    GroupH (lieRep ℤ n) 1 ≃ₗ[ℤ] SumAt (powerIndicator n) :=
  symmetric_of_exponent hn (symmetric_squarefree hn 0)

def prime_power (hp : p.Prime) {k : ℕ} (hk : 0 < k) (h : n = p^k) :
    GroupH (lieRep ℤ n) 1 ≃ₗ[ℤ] ZMod p :=
  (symmetric (h.symm ▸ pow_pos hp.pos k)).trans (power_at hp hk h)

theorem not_prime_power (hn : 1 ≤ n) (h : ∀ q : Nat.Primes, ¬∃ j : ℕ, 0 < j ∧ n = q.val^j) :
    Subsingleton (GroupH (lieRep ℤ n) 1) :=
  letI := power_none h
  (symmetric hn).injective.subsingleton

end LieLattice

end LieVertices

end
end CommutingLifts
