module

public import CommutingLifts.LieVerticesTraceRankParts

/-!
# The zero-vertex row gives a denominator-free lower bound on the norm rank
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

open Actual Counting Flags.Partition

theorem weyl_bot (G : Type) [Group G] :
    Nat.card (Weyl (⊥ : Subgroup G)) = Nat.card G := by
  have h := weyl_mul_card (⊥ : Subgroup G)
  rw [Subgroup.card_bot,mul_one,NormGroup,Subgroup.normalizer_eq_top,Subgroup.card_top] at h
  exact h

variable {K M ι : Type} [Field K] {p n : ℕ} [Fact p.Prime]
    {P : Subgroup (Sn n)} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K P) M]
    [IsScalarTower K (MonoidAlgebra K P) M] [Fintype ι]
    {d : Parts K P M ι} {Q : ι → Subgroup P} (a : Marks.Table d p Q)

include a in
theorem zero_count :
    Nat.card P * multiplicity Q ⊥ +
      (p-1) * (nextLevel p (Letter n) (⊥ : Subgroup P)).card * localSize p n 1 =
        (n-1).factorial := by
  have h := a.copies.one_step a.free (supported_bot p P (Letter n))
  rw [height_bot,weyl_bot,localSize_zero] at h
  exact h.symm

include a in
theorem zero_rank [FiniteDimensional K M] :
    multiplicity Q ⊥ ≤ finrank K (LinearMap.range (acting K P M).norm) := by
  let f : {i // Conjugate (Q i) ⊥} ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
  apply parts_rank d f
  intro j
  let : Nontrivial (d.summand (f j)) := (d.indecomp _).1
  obtain ⟨_,h⟩ := a.induction (f j)
  exact whole_norm h (j.property.card.symm.trans Subgroup.card_bot)

include a in
theorem table_bound [FiniteDimensional K M] :
    (n-1).factorial ≤ Nat.card P * finrank K (LinearMap.range (acting K P M).norm) +
      (p-1) * (nextLevel p (Letter n) (⊥ : Subgroup P)).card * localSize p n 1 :=
  (zero_count a).symm.le.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (zero_rank a)) _)

end
end CommutingLifts.LieVertices.TraceRank
