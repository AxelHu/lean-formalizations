module
public import CommutingLifts.LieVerticesCountingPrimeElements
public import CommutingLifts.LieVerticesCountingNormalizer
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The rank-one tail by cycle type
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Equiv.Perm Dynkin

variable {n p : ℕ} [hp : Fact p.Prime]

theorem full_cycles (hd : p ∣ n) (g : Sn n) :
    g.cycleType = Multiset.replicate (n/p) p ↔ g ^ p = 1 ∧ ∀ x, g x ≠ x := by
  have hc : Fintype.card (Letter n) = n := by
    rw [← Nat.card_eq_fintype_card, letter_card]
  have hsup : (∀ x, g x ≠ x) ↔ g.supportFinset.card = n := by
    conv_rhs => rhs; rw [← hc]
    rw [card_eq_iff_eq_univ]
    simp only [Finset.eq_univ_iff_forall,mem_supportFinset_iff]
  rw [hsup]
  constructor
  · intro h
    refine ⟨pow_prime_eq_one_iff.mpr (Multiset.eq_replicate.mp h).2,?_⟩
    rw [← sum_cycleType,h,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,Nat.div_mul_cancel hd]
  · rintro ⟨hpw,hfull⟩
    refine Multiset.eq_replicate.mpr ⟨?_,pow_prime_eq_one_iff.mp hpw⟩
    have he := g.sum_cycleType
    rw [cycleType_of_pow_prime_eq_one hpw,Multiset.sum_replicate,nsmul_eq_mul,
      Nat.cast_id,hfull] at he
    exact (Nat.div_eq_of_eq_mul_left hp.out.pos he.symm).symm

theorem cycle_count (T : Subgroup (Sn n)) (hn : 1 ≤ n) (hd : p ∣ n) :
    actionCount p 1 T (Letter n) =
      (univ.filter fun g : T => g.val.cycleType = Multiset.replicate (n/p) p).card := by
  let := letter_nonempty hn
  rw [rank_one_count]
  congr 1
  ext g
  rw [mem_freeElements, mem_filter, full_cycles hd, and_iff_right (mem_univ _)]
  exact and_congr ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩ Iff.rfl

theorem cycle_tail {ι : Type} [Fintype ι] {T : Subgroup (Sn n)}
    {Q : ι → Subgroup T} (hn : 1 ≤ n) (hd : p ∣ n)
    (h : Copies p (Letter n) Q (localSize p n))
    (hs : ∀ i, Supported (Q i) (Letter n) p) :
    tailDimension p Q 1 = p^(n/p-1) * (n/p-1).factorial *
      (univ.filter fun g : T => g.val.cycleType = Multiset.replicate (n/p) p).card := by
  let := letter_nonempty hn
  rw [action_tail h hs, cycle_count T hn hd, orbitFactor, pow_one, ite_eq_left hd, mul_comm]

end
end CommutingLifts.LieVertices.Counting
