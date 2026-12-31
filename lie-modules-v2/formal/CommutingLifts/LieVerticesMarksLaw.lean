module
public import CommutingLifts.LieVerticesMarksLie

/-!
# The rank tails and the full vertex law, weighted by dimensions of actual summands
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Dynkin
open Flags Flags.Symmetry Flags.Partition Flags.Partition.Normal Small.Bounds
open scoped Flags.Partition

namespace Marks
open Flags.Flat Flags.Flat.Shift
variable {K : Type} [Field K] {n p : ℕ} [Fact p.Prime] [CharP K p] {T : Subgroup (Sn n)}
    {M : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K T) M]
    [IsScalarTower K (MonoidAlgebra K T) M] {ι : Type} [Fintype ι]
    (gp : IsPGroup p T) (r : Restriction K T (lie K n) M) (d : Parts K T M ι)
open Counting

include gp r in
theorem has_table (hn : 1 ≤ n) :
    ∃ (ι : Type) (_ : Fintype ι) (d : Parts K T M ι) (Q : ι → Subgroup T), Table d p Q := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : FiniteDimensional K M := Module.Finite.of_injective r.iso.toLinearMap r.iso.injective
  obtain ⟨ι,fi,⟨c⟩⟩ := exists_parts (K := K) (G := T) (M := M)
  exact ⟨ι,fi,c,table gp r c hn⟩

include gp in
theorem restriction_table (K : Type) [Field K] [CharP K p] (hn : 1 ≤ n) :
    ∃ (ι : Type) (_ : Fintype ι) (d : Parts K T (Restriction.restrict K T (lie K n)) ι) (Q : ι → Subgroup T),
      Table d p Q :=
  has_table gp (Restriction.canonical K T (lie K n)) hn

variable {Q : ι → Subgroup T} {d}
omit [CharP K p] in
theorem Table.tail (a : Table d p Q) (hn : 1 ≤ n) (b : ℕ) :
    (∑ i, if b ≤ height p (Q i) then finrank K (d.summand i) else 0) =
      actionCount p b T (Letter n) * orbitFactor p n b := by
  let := Counting.letter_nonempty hn
  rw [← action_tail a.copies a.free b,tailDimension]
  simp_rw [a.size_of]

omit [CharP K p] in
theorem Table.law (a : Table d p Q) (hn : 1 ≤ n)
    {j : ℕ} (C : Counting.Chain p n j) {F : Subgroup T → Prop} (hF : Counting.Stable F) :
    Counting.probability (univ.filter (fun g => F (C.observed T g))) =
      ((∑ i, if F (Q i) then finrank K (d.summand i) else 0 : ℕ) : ℚ) /
        (n-1).factorial := by
  rw [C.law hn a.copies a.free hF,eventDimension]
  simp_rw [a.size_of]

end Marks

end LieVertices

end
end CommutingLifts
