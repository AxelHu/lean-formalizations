module

public import CommutingLifts.LieVerticesTraceRankTrace

/-!
# Counting the order-p fixed-point-free elements in the trace sum
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

open Counting

variable {G X : Type} [Group G] [Fintype G] [MulAction G X]
    (p : ℕ) [hp : Fact p.Prime]

theorem next_is_first :
    nextLevel p X (⊥ : Subgroup G) = stratum p G X 1 := by
  ext V
  rw [mem_nextLevel,mem_stratum,Subgroup.card_bot,mul_one]
  constructor
  · rintro ⟨hv,_,he⟩
    refine ⟨hv,?_⟩
    change Nat.log p (Nat.card V) = 1
    rw [he]
    simpa using Nat.log_pow hp.out.one_lt 1
  rintro ⟨hv,he⟩
  exact ⟨hv,bot_le,(card_height hv).trans (by rw [he,pow_one])⟩

theorem elements_count [Nonempty X] :
    (freeElements p G X).card =
       (p-1) * (nextLevel p X (⊥ : Subgroup G)).card := by
  rw [← rank_one_count,free_count,next_is_first,size_succ,size_zero]
  simp [mul_comm]

variable {p} {n : ℕ} {P : Subgroup (Sn n)}

theorem free_iff (g : P) (hne : g ≠ 1) :
    g ∈ freeElements p P (Letter n) ↔
      orderOf g.val = p ∧ ∀ x : Letter n, g.val x ≠ x := by
  rw [mem_freeElements]
  refine and_congr ?_ Iff.rfl
  have hn : g.val ≠ 1 := fun h => hne (Subtype.ext h)
  constructor
  · exact fun h => orderOf_eq_prime (congrArg Subtype.val h) hn
  intro h
  apply Subtype.ext
  change g.val^p = 1
  rw [← h,pow_orderOf_eq_one]

omit hp in
theorem cyclic_p (gp : IsPGroup p P) (g : P) :
    IsPGroup p (Subgroup.zpowers g.val) :=
  gp.of_injective (Subgroup.inclusion (Subgroup.zpowers_le.mpr g.property))
    (Subgroup.inclusion_injective _)

end
end CommutingLifts.LieVertices.TraceRank
