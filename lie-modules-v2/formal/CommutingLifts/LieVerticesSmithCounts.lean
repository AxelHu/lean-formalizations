module

public import CommutingLifts.LieVerticesSmithMatrices

/-!
# Multiplicities of the Smith factors

Count factors with absolute value one by reduction to the prime
field of order two. Count all factors by rationalization. The
difference is the multiplicity of two.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Signs

variable {G X : Type} [Group G] [MulAction G X] [Fintype X]
    (u : Side) (s : Signs G X) (w : A ℤ G)

def rationalRank : ℕ := finrank ℚ (operator u s ℚ w).range

structure Profile {ι : Type} {r : ℕ}
    (b : Basis.SmithNormalForm (operator u s ℤ w).range ι r) : Prop where
  rank : r = rationalRank u s w
  factors : ∀ i, (b.a i).natAbs = 1 ∨ (b.a i).natAbs = 2
  ones : Fintype.card {i : Fin r // (b.a i).natAbs = 1} = rationalRank u (plain G X) w
  growth : rationalRank u (plain G X) w ≤ rationalRank u s w
  twos : Fintype.card {i : Fin r // (b.a i).natAbs = 2} =
    rationalRank u s w - rationalRank u (plain G X) w

theorem unsigned_rank (h : Saturated (operator u (plain G X) ℤ w).range)
    (K : Type) [Field K] :
    finrank K (operator u (plain G X) K w).range = rationalRank u (plain G X) w := by
  obtain ⟨r,b⟩ := (operator u (plain G X) ℤ w).range.smithNormalForm (Pi.basisFun ℤ X)
  exact (rank_of_saturated b h (vector_extension K X) (operator_extension u _ K w)).trans
    (rank_char_zero b (vector_extension ℚ X) (operator_extension u _ ℚ w)).symm

theorem profile_of_bounds (h : Saturated (operator u (plain G X) ℤ w).range)
    (hs : Bound 2 (operator u s ℤ w).range) {ι : Type} [Fintype ι] {r : ℕ}
    (b : Basis.SmithNormalForm (operator u s ℤ w).range ι r) : Profile u s w b := by
  have hr : r = rationalRank u s w :=
    (rank_char_zero b (vector_extension ℚ X) (operator_extension u s ℚ w)).symm
  have hf := (two_iff b).mp hs
  have ho : Fintype.card {i : Fin r // (b.a i).natAbs = 1} = rationalRank u (plain G X) w := by
    rw [← count_ones b hs (vector_extension (ZMod 2) X) (operator_extension u s (ZMod 2) w),
      unsigned_mod_two,unsigned_rank u w h]
  refine ⟨hr,hf,ho,?_,?_⟩
  · rw [← ho,← hr]
    exact (Fintype.card_le_of_injective _ Subtype.val_injective).trans
      (Fintype.card_fin r).le
  · have he : Fintype.card {i : Fin r // (b.a i).natAbs = 2} =
        Fintype.card {i : Fin r // ¬(b.a i).natAbs = 1} := by
      apply Fintype.card_congr
      refine Equiv.subtypeEquiv (Equiv.refl _) ?_
      intro i
      change (b.a i).natAbs = 2 ↔ ¬(b.a i).natAbs = 1
      rcases hf i with hi | hi <;> rw [hi] <;> decide
    rw [he,Fintype.card_subtype_compl,Fintype.card_fin,ho,hr]

end
end CommutingLifts.LieVertices.Smith
