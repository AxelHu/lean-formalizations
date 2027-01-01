import PDIndices

/-! # Copying one factor of a positive event -/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal
noncomputable section

namespace ProductRates

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]

omit [MetricSpace X] [MetricSpace Y] in
/-- The entries y and z are two independent copies. A full event for their
joint law may be intersected with both copies of the original event. -/
theorem copy_event {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {A : Set (X × Y)} {B : Set (Y × Y)} {C : Set (X × Y × Y)}
    (ha : MeasurableSet A) (hm : (μ.prod ν) A ≠ 0) (hb : (ν.prod ν) Bᶜ = 0)
    (h : ∀ x y z, (x,y) ∈ A → (x,z) ∈ A → (y,z) ∈ B → (x,y,z) ∈ C) :
    (μ.prod (ν.prod ν)) C ≠ 0 := by
  intro hz
  apply hm
  apply Measure.measure_prod_null_of_ae_null ha
  filter_upwards [Measure.measure_ae_null_of_prod_null hz] with x hx
  let T := Prod.mk x ⁻¹' A
  have hs : (T ×ˢ T) \ Bᶜ ⊆ Prod.mk x ⁻¹' C := by
    intro p hp
    exact h x p.1 p.2 hp.1.1 hp.1.2 (not_not.mp hp.2)
  have hk : (ν.prod ν) ((T ×ˢ T) \ Bᶜ) = 0 := measure_mono_null hs hx
  rw [measure_diff_null hb, Measure.prod_prod, mul_eq_zero] at hk
  exact hk.elim id id

theorem sq_bound (a b c R : ℝ≥0∞) (s t : ℝ≥0)
    (ha : a*b ≤ R ^ (s : ℝ)) (hb : a*c ≤ R ^ (s : ℝ))
    (hc : b*c ≤ R ^ (t : ℝ)) :
    a*(b*c) ≤ R ^ ((↑(s + t / 2) : ℝ)) := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ← ENNReal.rpow_mul]
  have he : (↑(s + t / 2) : ℝ) * 2 = (s : ℝ) + (s : ℝ) + (t : ℝ) := by
    push_cast
    ring
  rw [he, ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
    ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
  exact le_trans (le_of_eq (show (a * (b*c))^2 = (a*b)*(a*c)*(b*c) by ring))
    (mul_le_mul' (mul_le_mul' ha hb) hc)

/-- A local estimate without any choice of a common dyadic grid. -/
theorem three_balls {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {s t : ℝ≥0} {x : X} {y z : Y}
    (ha : (x,y) ∈ regular (μ.prod ν) s) (hb : (x,z) ∈ regular (μ.prod ν) s)
    (hc : (y,z) ∈ regular (ν.prod ν) t) :
    (x,y,z) ∈ regular (μ.prod (ν.prod ν)) (s + t / 2) := by
  obtain ⟨A, hA, ha⟩ := ha
  obtain ⟨B, hB, hb⟩ := hb
  obtain ⟨C, hC, hc⟩ := hc
  refine ⟨min A (min B C), lt_min hA (lt_min hB hC), ?_⟩
  intro r hr h
  have h₁ := ha r hr (h.trans_le (min_le_left _ _))
  have ht := h.trans_le (min_le_right _ _)
  have h₂ := hb r hr (ht.trans_le (min_le_left _ _))
  have h₃ := hc r hr (ht.trans_le (min_le_right _ _))
  simp only [← closedBall_prod_same, Measure.prod_prod] at h₁ h₂ h₃ ⊢
  exact sq_bound _ _ _ _ s t h₁ h₂ h₃

end ProductRates
