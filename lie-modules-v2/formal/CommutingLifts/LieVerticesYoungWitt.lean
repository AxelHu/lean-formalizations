module

public import CommutingLifts.LieVerticesYoungContributions

/-!
# Comparison of multigraded primitive dimensions by elimination
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule
open scoped Classical TensorProduct

variable {A B D K : Type} [Field K] {w : A → Multiset D} {α β : Multiset D} {x : A} {N p : ℕ}

theorem rational_ordinary [CharZero K] (hw : Positive w) (hf : (bounded w N).Finite)
    (hα : α.card ≤ N) : piece K w α = ordinary K w α :=
  piece_eq_ordinary hw hf hα (fun _ x _ _ hm _ _ h => (X_charZero x hm).mp h)

theorem nodup_copies (hα : α.Nodup) (hβ : 0 < β.card) {m : ℕ}
    (hm : 0 < m) (he : m • β = α) : m = 1 := by
  obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp hβ
  have h := Multiset.nodup_iff_count_le_one.mp hα a
  rw [← he,Multiset.count_nsmul] at h
  have ht := Nat.le_mul_of_pos_right m (Multiset.count_pos.mpr ha)
  omega

theorem multilinear_ordinary (K : Type) [Field K] (hw : Positive w)
    (hf : (bounded w N).Finite) (hα : α.card ≤ N) (ht : α.Nodup) :
    piece K w α = ordinary K w α :=
  piece_eq_ordinary hw hf hα (fun _ _ _ _ hm hβ he _ => nodup_copies ht hβ hm he)

/-- A weighted version, allowing arbitrarily many derived letters of high degree. -/
theorem primitive_rank (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hw : Positive w) (hf : (bounded w N).Finite) (hα : α.card ≤ N) :
    finrank K (piece K w α) =
      ∑ j ∈ range (N+1), finrank ℚ (piece ℚ w (quotient (p^j) α)) := by
  have hp : Nat.Prime p := Fact.out
  have hq (j : ℕ) : (quotient (p^j) α).card ≤ N :=
    (quotient_card (pow_pos hp.pos _) _).trans hα
  refine elimination N (fun {_} f => finrank K (piece K f α) =
      ∑ j ∈ range (N+1), finrank ℚ (piece ℚ f (quotient (p^j) α))) ?_ ?_ w hw hf
  · intro T f _ _ ht
    rw [piece_empty K ht hα,finrank_bot]
    symm
    exact sum_eq_zero fun j _ => by rw [piece_empty ℚ ht (hq j),finrank_bot]
  intro T f hpos hfin y _ ih
  rw [rank_step K hpos hfin hα y,ih,contribution_sum (p := p) hpos hα y,← sum_add_distrib]
  exact sum_congr rfl fun j _ => (rank_step ℚ hpos hfin (hq j) y).symm

/-- No choice of a PBW basis or comparison of formal power series is needed. -/
theorem rank_excess (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hw : Positive w) (hf : (bounded w N).Finite) (hα : α.card ≤ N) :
    finrank K (piece K w α) - finrank ℚ (piece ℚ w α) =
      ∑ i ∈ range N, finrank ℚ (ordinary ℚ w (quotient (p^(i+1)) α)) := by
  rw [primitive_rank K p hw hf hα,sum_range_succ',pow_zero,quotient_one,
    Nat.add_sub_cancel]
  have hp : Nat.Prime p := Fact.out
  apply sum_congr rfl
  intro i _
  rw [rational_ordinary hw hf ((quotient_card (pow_pos hp.pos _) _).trans hα)]

theorem rank_monotone (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hw : Positive w) (hf : (bounded w N).Finite) (hα : α.card ≤ N) :
    finrank ℚ (piece ℚ w α) ≤ finrank K (piece K w α) := by
  rw [primitive_rank K p hw hf hα,sum_range_succ',pow_zero,quotient_one]
  exact Nat.le_add_left _ _

end
end CommutingLifts.LieVertices.Young
