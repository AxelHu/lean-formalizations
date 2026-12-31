module

public import CommutingLifts.LieVerticesTraceRankCharacter

/-!
# Reduction of local norm coverage to individual rational traces
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

open Counting Smith

variable {p n : ℕ} [Fact p.Prime]

theorem Away.rank (hn : 1 ≤ n) (h : Away p n) : RankFormula p n := by
  intro P gp
  let := letter_nonempty hn
  have he := sum_congr (s₁ := univ) rfl (fun g _ => summand hn h gp g)
  rw [sum_add_distrib,sum_trace,← sum_filter] at he
  have hf : univ.filter (fun g : P => g ∈ freeElements p P (Letter n)) =
      freeElements p P (Letter n) := by ext g; simp
  rw [hf,sum_const,elements_count p,sum_ite_eq',ite_eq_left (mem_univ _),nsmul_eq_mul] at he
  apply Nat.cast_injective (R := ℚ)
  simpa only [Nat.cast_add,Nat.cast_mul] using he

theorem of_away (hn : 1 ≤ n) (h : Away p n) : ReducedAt p n :=
  of_rank hn (h.rank hn)

theorem of_trace (hn : 1 ≤ n) (h : CharacterFormula p n) : ReducedAt p n :=
  of_away hn h.away

end
end CommutingLifts.LieVertices.TraceRank
