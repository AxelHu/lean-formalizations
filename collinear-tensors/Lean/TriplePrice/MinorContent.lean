module
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# One primitive polynomial per family of minors

No discreteness, principal maximal ideal, or assumption about the cardinality
of the residue field is used.  The zero family is assigned the obstruction 1.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Descent

open MvPolynomial IsLocalRing Finset

variable {R σ ι : Type*} [CommRing R] [IsDomain R] [ValuationRing R]

theorem least_factor (a : ι → R) (s : Finset ι) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, a i ∣ a j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert i s _ ih =>
    by_cases h : s.Nonempty
    · obtain ⟨j, hj, hj'⟩ := ih h
      obtain ⟨c, hdiv | hdiv⟩ := ValuationRing.cond (a i) (a j)
      · refine ⟨i, mem_insert_self .., ?_⟩
        intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact dvd_refl _
        exact dvd_trans ⟨c, hdiv.symm⟩ (hj' k hk)
      · refine ⟨j, mem_insert_of_mem hj, ?_⟩
        intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact ⟨c, hdiv.symm⟩
        exact hj' k hk
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem primitive_factor (p : MvPolynomial σ R) :
    ∃ (a : R) (q : MvPolynomial σ R), p = C a * q ∧
      MvPolynomial.map (residue R) q ≠ 0 ∧ q.totalDegree = p.totalDegree := by
  classical
  by_cases h : p = 0
  · exact ⟨0, 1, by simp [h]⟩
  obtain ⟨m, hm, hdiv⟩ := least_factor p.coeff p.support (support_nonempty.mpr h)
  have hcoeff := mem_support_iff.mp hm
  have hd : C (p.coeff m) ∣ p := by
    rw [C_dvd_iff_dvd_coeff]
    intro n
    by_cases hn : n ∈ p.support
    · exact hdiv n hn
    · rw [not_iff_not.mpr mem_support_iff, not_not] at hn
      rw [hn]
      exact dvd_zero _
  obtain ⟨q, hq⟩ := hd
  have hc : q.coeff m = 1 := by
    apply mul_left_cancel₀ hcoeff
    rw [mul_one, ← coeff_C_mul, ← hq]
  have hn : q ≠ 0 := fun e => h (by rw [hq, e, mul_zero])
  refine ⟨p.coeff m, q, hq, ?_, ?_⟩
  · intro eq
    have e := congrArg (fun r : MvPolynomial σ (ResidueField R) => r.coeff m) eq
    simp [coeff_map, hc] at e
  · rw [hq, totalDegree_mul_of_isDomain (by simpa using hcoeff) hn, totalDegree_C,
      zero_add]

/-- This selection is independent of a future evaluation and of the threshold.
The winning polynomial supplies a lower bound for every member of its family. -/
theorem primitive_winner [Fintype ι] [Nonempty ι] (p : ι → MvPolynomial σ R) :
    ∃ (i : ι) (a : R) (q : MvPolynomial σ R), p i = C a * q ∧
      MvPolynomial.map (residue R) q ≠ 0 ∧ q.totalDegree = (p i).totalDegree ∧
      ∀ j, C a ∣ p j := by
  choose a q ha hr ht using fun i => primitive_factor (p i)
  obtain ⟨i, _, hi⟩ := least_factor a univ univ_nonempty
  refine ⟨i, a i, q i, ha i, hr i, ht i, fun j => ?_⟩
  rw [ha j]
  exact dvd_mul_of_dvd_left (map_dvd C (hi j (mem_univ j))) _

end TriplePrice.Descent
