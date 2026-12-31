module

public import CommutingLifts.LieVerticesYoungInduction

/-!
# Coordinatewise roots of multidegrees
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module
open scoped Classical TensorProduct

variable {D : Type} {α β : Multiset D} {k : ℕ}

/-- Coordinatewise divisibility of the multiplicity vector. -/
def Divides (k : ℕ) (α : Multiset D) := ∃ β : Multiset D, k • β = α

/-- The multidegree divided by k, with the zero multidegree for a missing root. -/
def quotient (k : ℕ) (α : Multiset D) : Multiset D :=
  if h : Divides k α then Classical.choose h else 0

theorem quotient_spec (h : Divides k α) : k • quotient k α = α := by
  rw [quotient,dite_eq_left h]
  exact Classical.choose_spec h

theorem quotient_missing (h : ¬ Divides k α) : quotient k α = 0 := by
  rw [quotient,dite_eq_right h]

theorem quotient_eq (hk : 0 < k) (he : k • β = α) : quotient k α = β :=
  nsmul_right_injective hk.ne' ((quotient_spec ⟨β,he⟩).trans he.symm)

theorem quotient_iff (hk : 0 < k) (hβ : 0 < β.card) :
    β = quotient k α ↔ k • β = α := by
  refine ⟨?_,fun h => (quotient_eq hk h).symm⟩
  intro he
  by_cases h : Divides k α
  · rw [he,quotient_spec h]
  rw [quotient_missing h] at he
  exact (Multiset.card_pos.mp hβ he).elim

theorem quotient_one (α : Multiset D) : quotient 1 α = α := quotient_eq one_pos (one_smul _ _)

theorem quotient_card (hk : 0 < k) (α : Multiset D) : (quotient k α).card ≤ α.card := by
  by_cases h : Divides k α
  · have he := congrArg Multiset.card (quotient_spec h)
    rw [Multiset.card_nsmul] at he
    exact (Nat.le_mul_of_pos_left _ hk).trans he.le
  rw [quotient_missing h,Multiset.card_zero]
  exact Nat.zero_le _

theorem divides_counts [DecidableEq D] :
    Divides k α ↔ ∀ d, k ∣ α.count d := by
  constructor
  · rintro ⟨β,rfl⟩ d
    rw [Multiset.count_nsmul]
    exact dvd_mul_right _ _
  intro h
  refine ⟨∑ d ∈ α.toFinset, (α.count d / k) • ({d} : Multiset D),?_⟩
  apply Multiset.ext.mpr
  intro d
  rw [Multiset.count_nsmul,Multiset.count_sum']
  have he : ∀ i : D, i ≠ d →
      Multiset.count d ((α.count i / k) • ({i} : Multiset D)) = 0 := by
    intro i hi
    have hdi : d ∉ ({i} : Multiset D) := by simpa using Ne.symm hi
    rw [Multiset.count_nsmul,Multiset.count_eq_zero.mpr hdi,mul_zero]
  by_cases hd : d ∈ α
  · rw [sum_eq_single_of_mem d (Multiset.mem_toFinset.mpr hd) (fun i _ hi => he i hi),
      Multiset.count_nsmul,Multiset.count_singleton_self,mul_one,Nat.mul_div_cancel' (h d)]
  rw [sum_eq_zero,mul_zero,Multiset.count_eq_zero.mpr hd]
  exact fun i hi => he i <| by rintro rfl; exact hd (Multiset.mem_toFinset.mp hi)

theorem quotient_count [DecidableEq D] (hk : 0 < k) (h : Divides k α) (d : D) :
    (quotient k α).count d = α.count d / k := by
  have he := congrArg (Multiset.count d) (quotient_spec h)
  rw [Multiset.count_nsmul] at he
  rw [← he,Nat.mul_div_cancel_left _ hk]

end
end CommutingLifts.LieVertices.Young
