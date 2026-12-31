module

public import CommutingLifts.LieVerticesTraceRankIdeal

/-!
# The modular lower bound suffices once the rational norm rank is known
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

open Actual Smith Counting

variable {p n : ℕ} [Fact p.Prime] {P : Subgroup (Sn n)}

theorem modular_bound (K : Type) [Field K] [CharP K p] (hn : 1 ≤ n) (gp : IsPGroup p P) :
    (n-1).factorial ≤ Nat.card P * finrank K (LinearMap.range (sub (lieRep K n) P).norm) +
      (p-1) * (nextLevel p (Letter n) (⊥ : Subgroup P)).card * localSize p n 1 := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let r := Restriction.canonical K P (lie K n)
  let : FiniteDimensional K (Restriction.restrict K P (lie K n)) :=
    Module.Finite.of_injective r.iso.toLinearMap r.iso.injective
  obtain ⟨ι,fi,d,Q,h⟩ := Marks.restriction_table gp K hn
  rw [← lie_rank]
  exact table_bound h

/-- The required rank statement is entirely over the rationals. -/
def RankFormula (p n : ℕ) : Prop :=
  ∀ P : Subgroup (Sn n), IsPGroup p P →
    Nat.card P * finrank ℚ (LinearMap.range (sub (lieRep ℚ n) P).norm) +
      (p-1) * (nextLevel p (Letter n) (⊥ : Subgroup P)).card * localSize p n 1 =
        (n-1).factorial

theorem of_rank (hn : 1 ≤ n) (h : RankFormula p n) : ReducedAt p n := by
  intro _ P gp _
  apply norm_of_comparison
  have hle := modular_bound (ZMod p) hn gp
  rw [← h P gp] at hle
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hle) Nat.card_pos

end
end CommutingLifts.LieVertices.TraceRank
