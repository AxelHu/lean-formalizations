import Predictable

/-!
Compare a fine prefix law Q to a coarse prefix law P on a countable
alphabet I. The reading A of that alphabet can have arbitrary fibres.
No absolute continuity or full support is used.
-/

noncomputable section
namespace FlagRecovery.Charge
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical

variable {I J : Type*} [Countable I]
    [MeasurableSpace I] [MeasurableSingletonClass I]

def mass (P : Measure I) (A : I → J) (j : J) : ℝ≥0∞ :=
  P {i | A i = j}

theorem by_cell (P : Measure I) (A : I → J) (j : J) :
    (∑' i, if j = A i then P {i} else 0) = mass P A j := by
  let E := {i | A i = j}
  have he : MeasurableSet E := (Set.to_countable E).measurableSet
  have f := lintegral_countable' (μ := P) (E.indicator (fun _ => (1 : ℝ≥0∞)))
  rw [lintegral_indicator he, setLIntegral_const, one_mul] at f
  refine Eq.trans ?_ f.symm
  apply tsum_congr
  intro i
  by_cases h : j = A i
  · simp [E,h]
  · simp [E,h,Ne.symm h]

theorem disintegrate (P : Measure I) (A : I → J) (u : J → ℝ≥0∞) :
    (∑' i, P {i} * u (A i)) = ∑' j, mass P A j * u j := by
  calc
    _ = ∑' i, ∑' j, (if j = A i then P {i} else 0) * u j := by
      apply tsum_congr
      intro i
      simp
    _ = _ := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro j
      rw [ENNReal.tsum_mul_right,by_cell]

theorem normalized (Q : Measure I) [IsProbabilityMeasure Q] (A : I → J) :
    (∑' j, mass Q A j) = 1 := by
  have h := disintegrate Q A (fun _ => 1)
  have e := lintegral_countable' (μ := Q) (fun _ => (1:ℝ≥0∞))
  simp only [mul_one] at h
  simp at e
  exact h.symm.trans e.symm

def score (P Q : Measure I) (A : I → J) (i : I) :=
  P {i} / Q {i} * (mass Q A (A i) / mass P A (A i))

theorem fibre (P Q : Measure I) [IsProbabilityMeasure Q] (A : I → J) :
    (∫⁻ i, score P Q A i ∂Q) ≤ 1 := by
  let u (j : J) := mass Q A j / mass P A j
  rw [lintegral_countable']
  calc
    _ ≤ ∑' i, P {i} * u (A i) := by
      apply ENNReal.tsum_le_tsum
      intro i
      unfold score
      rw [mul_comm _ (Q {i}), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ENNReal.mul_div_le (zero_le _)
    _ = _ := disintegrate P A u
    _ ≤ ∑' j, mass Q A j := ENNReal.tsum_le_tsum fun _ => ENNReal.mul_div_le
    _ = 1 := normalized Q A

end FlagRecovery.Charge
