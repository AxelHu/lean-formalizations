module

public import CommutingLifts.LieVerticesYoungWitt

/-!
# Specialization to ordinary multidegrees
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule
open scoped Classical TensorProduct

variable {A K : Type} [Field K] {α : Multiset A}

def singleWeight (a : A) : Multiset A := {a}

theorem single_positive (A : Type) : Positive (@singleWeight A) :=
  fun _ => by simp [singleWeight]

theorem degree_single (v : List A) : degree singleWeight v = (v : Multiset A) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [degree_cons,ih]
    exact Multiset.coe_add [a] v

theorem single_bounded (A : Type) [Finite A] (N : ℕ) :
    (bounded (@singleWeight A) N).Finite := by
  suffices h : {v : List A | v.length ≤ N}.Finite by
    simpa only [bounded,degree_single,Multiset.coe_card] using h
  induction N with
  | zero =>
    exact (Set.finite_singleton ([] : List A)).subset fun v hv =>
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hv)
  | succ n ih =>
    have hf := ((Set.finite_univ : (Set.univ : Set A).Finite).prod ih).image
      (fun q : A × List A => q.1 :: q.2)
    apply (hf.insert []).subset
    rintro (_ | ⟨a,v⟩) hv
    · exact Set.mem_insert _ _
    right
    exact ⟨(a,v),⟨Set.mem_univ _,Nat.le_of_succ_le_succ hv⟩,rfl⟩

theorem single_grade (K : Type) [Field K] (s : List A) :
    homogeneous K singleWeight (s : Multiset A) = rearrangements K s := by
  simp only [homogeneous,rearrangements,degree_single,Multiset.coe_eq_coe]

theorem single_ordinary (K : Type) [Field K] (s : List A) :
    ordinary K singleWeight (s : Multiset A) = span K (comb K '' {v | v.Perm s}) := by
  simp only [ordinary,degree_single,Multiset.coe_eq_coe]

theorem single_piece (K : Type) [Field K] [Finite A] {s : List A} (hs : s.Nodup) :
    piece K singleWeight (s : Multiset A) = span K (comb K '' {v | v.Perm s}) := by
  rw [multilinear_ordinary (α := (s : Multiset A)) K (single_positive A) (single_bounded A s.length)
      (by simp) hs,single_ordinary]

/-- Witt rank in multidegree α, realized in the associative word algebra. -/
def witt (α : Multiset A) := finrank ℚ (ordinary ℚ singleWeight α)

theorem witt_zero (A : Type) : witt (0 : Multiset A) = 0 := by
  have ho : ordinary ℚ singleWeight (0 : Multiset A) = ⊥ :=
    eq_bot_iff.mpr ((ordinary_le _ _ _).trans (piece_zero ℚ (single_positive A)).le)
  rw [witt,ho,finrank_bot]

def excess (p : ℕ) (α : Multiset A) : ℕ :=
  ∑ i ∈ (range α.card).filter (fun i => Divides (p^(i+1)) α), witt (quotient (p^(i+1)) α)

theorem excess_eq (p : ℕ) (α : Multiset A) :
    excess p α = ∑ i ∈ range α.card, witt (quotient (p^(i+1)) α) := by
  rw [excess,sum_filter]
  apply sum_congr rfl
  intro i _
  split
  · rfl
  rename_i h
  rw [quotient_missing h,witt_zero]

theorem primitive_excess [Finite A] (K : Type) [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (α : Multiset A) :
    finrank K (piece K singleWeight α) - finrank ℚ (piece ℚ singleWeight α) = excess p α := by
  rw [excess_eq]
  exact rank_excess K p (single_positive A) (single_bounded A α.card) le_rfl

end
end CommutingLifts.LieVertices.Young
