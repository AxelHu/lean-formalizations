module

public import CommutingLifts.LieVerticesSmallThreshold
public import CommutingLifts.LieVerticesSmallTiny
public import CommutingLifts.LieVerticesSmallOdd

/-!
# The two thresholds for the actual Dynkin ideal

The degree n is positive throughout. At a prime not dividing n,
the indecomposable threshold uses the explicit projectors, not
the rank formula for projective covers.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Actual Module

variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ}

theorem split_of_not_dvd (hn : 4 ≤ n) (hd : ¬ p ∣ n) :
    Decomposable (GroupRing K n) (lie K n) := by
  by_cases h : p = 2
  · subst p
    exact char_two_split K (by omega) hd
  · have hu : ¬ p ∣ 2 := fun h' =>
      h ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
    have h₂ : (2 : K) ≠ 0 := by simpa using mt (CharP.cast_eq_zero_iff K p 2).mp hu
    rcases show n = 4 ∨ 5 ≤ n by omega with rfl | h₅
    · exact signed_split_four K h₂
    · exact signed_split_of_five K h₅ h₂ (mt (CharP.cast_eq_zero_iff K p n).mp hd)

theorem indecomposable_of_not_dvd_iff (hn : 1 ≤ n) (hd : ¬ p ∣ n) :
    Indecomposable (GroupRing K n) (lie K n) ↔ n ≤ 3 := by
  constructor
  · intro h
    by_contra ht
    exact h.2 (split_of_not_dvd K p (by omega) hd)
  · exact tiny K hn

/-- Both branches of the projective-part proposition. -/
theorem label_thresholds (hn : 1 ≤ n) :
    (p ∣ n → (HasProjective (lie K n) ↔ 5 ≤ n)) ∧
    (¬ p ∣ n → Projective (GroupRing K n) (lie K n) ∧
      (Indecomposable (GroupRing K n) (lie K n) ↔ n ≤ 3)) :=
  ⟨has_projective_of_dvd_iff K p hn, fun hd =>
    ⟨(projective_iff K p hn).mpr hd,indecomposable_of_not_dvd_iff K p hn hd⟩⟩

end
end CommutingLifts.LieVertices.Small
