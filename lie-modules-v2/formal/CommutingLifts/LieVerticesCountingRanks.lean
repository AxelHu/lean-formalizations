module
public import CommutingLifts.LieVerticesCountingActions

/-!
# Exact ranks and their multiplicities, including empty strata
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

variable {G X : Type} [Group G] [Fintype G] [MulAction G X] {p b : ℕ} [hp : Fact p.Prime]
    {ι : Type} [Fintype ι] {Q : ι → Subgroup G}

def copiesAt (p : ℕ) (Q : ι → Subgroup G) (b : ℕ) :=
  (univ.filter fun i : ι => height p (Q i) = b).card

def unitDim (p t b : ℕ) := t / p^b * size p b

theorem size_pos (p b : ℕ) [hp : Fact p.Prime] : 0 < size p b := by
  apply Finset.prod_pos
  intro i _
  exact Nat.sub_pos_of_lt (one_lt_pow₀ hp.out.one_lt (by omega))

theorem unit_eq {V : Subgroup G} (hv : Supported V X p) (he : height p V = b) :
    unitDim p (Nat.card G) b = V.index * size p b := by
  have h := V.index_mul_card
  rw [card_height hv,he] at h
  rw [unitDim,Nat.div_eq_of_eq_mul_left (pow_pos hp.out.pos b) h.symm]

theorem tail_difference (hs : ∀ i, Supported (Q i) X p) (b : ℕ) :
    tailDimension p Q b =
      copiesAt p Q b * unitDim p (Nat.card G) b + tailDimension p Q (b+1) := by
  unfold tailDimension copiesAt
  rw [← smul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases he : height p (Q i) = b
  · rw [unit_eq (hs i) he]
    simp [he]
  · have hiff : b ≤ height p (Q i) ↔ b + 1 ≤ height p (Q i) := by omega
    simp [hiff,he]

theorem rank_multiplicity (hs : ∀ i, Supported (Q i) X p) (b : ℕ) :
    copiesAt p Q b =
      (tailDimension p Q b - tailDimension p Q (b+1)) / unitDim p (Nat.card G) b := by
  rw [tail_difference hs b,Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos (copiesAt p Q b) with he|hpos
  · simp [he]
  · obtain ⟨i,hi⟩ := card_pos.mp hpos
    have hunit : 0 < unitDim p (Nat.card G) b := by
      rw [unit_eq (hs i) (mem_filter.mp hi).2]
      exact Nat.mul_pos Subgroup.index_pos (size_pos p b)
    exact (Nat.mul_div_cancel _ hunit).symm

theorem stratum_card (p b : ℕ) [hp : Fact p.Prime] (G X : Type) [Group G] [Fintype G]
    [MulAction G X] [Nonempty X] :
    (stratum p G X b).card = actionCount p b G X / (size p b * p^(b.choose 2)) := by
  rw [free_count,Nat.mul_div_cancel _ (Nat.mul_pos (size_pos p b) (pow_pos hp.out.pos _))]

end
end CommutingLifts.LieVertices.Counting
