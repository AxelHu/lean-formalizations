module

public import CommutingLifts.LieVerticesSignedCyclePartition
public import CommutingLifts.LieVerticesCycleCountDifference

/-!
# Orbit counts and Dynkin ranks for integral signed actions
-/

@[expose] public section

namespace CommutingLifts.LieVertices.SignedCycle
noncomputable section

open Module Dynkin Higher CycleCount
open scoped Classical

variable {n : ℕ} {X M : Type} [MulAction (Sn n) X] [AddCommGroup M] [Module ℤ M]
    {ρ : Representation ℤ (Sn n) M} (b : Monomial ρ X)
variable {K : Type} [Field K] {ξ : K}
variable [Fintype X]

theorem count_eq (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    count b ξ = Fintype.card (Full n X) + Fintype.card (NegativeHalf b) := by
  rw [count, Fintype.card_congr (goodEquiv b hn hξ), Fintype.card_sum]

theorem loss_eq (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    loss b ξ 2 = Fintype.card (NegativeHalf b) :=
  Fintype.card_congr (lostEquiv b hn hξ)

theorem stripped_count (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    count (stripped b 2 2) ξ = Fintype.card (Full n X) :=
  Fintype.card_congr (keepEquiv b hn hξ)

/-- No admissible orbit is lost at an odd prime. -/
theorem loss_at_prime (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) {p : ℕ} (hp : p.Prime) :
    loss b ξ p = if p = 2 then Fintype.card (NegativeHalf b) else 0 := by
  split
  next h =>
    subst p
    exact loss_eq b hn hξ
  next h =>
    apply loss_zero b hn hξ (coeff_sq b)
    exact fun hd => h (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one)

variable [CharZero K]

/-- Rank of the Dynkin operator after scalar extension to the given field. -/
theorem operator_rank (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    finrank K ((ρ.asAlgebraHom (Smith.element ℤ n)).baseChange K).range =
      Fintype.card (Full n X) + Fintype.card (NegativeHalf b) :=
  (CycleCount.operator_rank b hn hξ).trans (count_eq b hn hξ)

/-- Once the signs are removed, only full orbits contribute to the rank. -/
theorem stripped_rank (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    finrank K (((poweredRep b (stripExponent 2 2)).asAlgebraHom
      (Smith.element ℤ n)).baseChange K).range = Fintype.card (Full n X) :=
  (CycleCount.operator_rank (stripped b 2 2) hn hξ).trans (stripped_count b hn hξ)

theorem rank_difference (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    finrank K ((ρ.asAlgebraHom (Smith.element ℤ n)).baseChange K).range -
      finrank K (((poweredRep b (stripExponent 2 2)).asAlgebraHom
        (Smith.element ℤ n)).baseChange K).range = Fintype.card (NegativeHalf b) :=
  (CycleCount.rank_difference b hn hξ Nat.prime_two (by decide) (coeff_sq b)).trans
    (loss_eq b hn hξ)

end
end CommutingLifts.LieVertices.SignedCycle
