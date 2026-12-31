import Approximation
import Mathlib.MeasureTheory.Integral.Prod

/-! ### CountCell -/

noncomputable section

open scoped Classical BigOperators

namespace Histogram

/-! Finite labels over an arbitrary probability space. A column
of volume v has density p/v, including when its mass is zero. -/

open MeasureTheory Real

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
  [MeasurableSingletonClass I] [Fintype I] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {v : ℝ} {p : Ω → I → ℝ}

def reference (μ : Measure Ω) (I : Type*) [MeasurableSpace I] (v : ℝ) :=
  μ.prod (ENNReal.ofReal v • (Measure.count : Measure I))

def spread (p : Ω → I → ℝ) (v : ℝ) (x : Ω × I) := p x.1 x.2 / v

def discrete (μ : Measure Ω) (p : Ω → I → ℝ) :=
  -∫ x, ∑ i, p x i * log (p x i) ∂μ

lemma one_cell {a : ℝ} (hv : 0 < v) :
    v * (a / v * log (a / v)) = a * log a - a * log v := by
  by_cases ha : a = 0
  · simp [ha]
  rw [log_div ha hv.ne', ← mul_assoc, mul_div_cancel₀ _ hv.ne']
  ring

omit [MeasurableSpace Ω] in
lemma columns (hv : 0 < v) (hp : ∀ x, ∑ i, p x i = 1) (x : Ω) :
    (∫ i, spread p v (x,i) * log (spread p v (x,i))
      ∂(ENNReal.ofReal v • (Measure.count : Measure I))) =
      (∑ i, p x i * log (p x i)) - log v := by
  rw [integral_smul_measure, integral_count, ENNReal.toReal_ofReal hv.le, smul_eq_mul,
    Finset.mul_sum]
  simp only [spread, one_cell hv, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]

theorem exact_shift (hv : 0 < v) (hp : ∀ x, ∑ i, p x i = 1)
    (hf : Integrable (fun x => spread p v x * log (spread p v x)) (reference μ I v)) :
    entropy (reference μ I v) (spread p v) = discrete μ p + log v := by
  unfold reference at hf
  have h := hf.integral_prod_left
  simp_rw [columns hv hp] at h
  have hi : Integrable (fun x => ∑ i, p x i * log (p x i)) μ := by
    simpa only [Pi.add_def, sub_add_cancel] using h.add (integrable_const (log v))
  unfold entropy discrete reference
  rw [integral_prod _ hf]
  simp_rw [columns hv hp]
  rw [integral_sub hi (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  ring

end Histogram
end

/-! ### CountTransfer -/

noncomputable section

open scoped Classical BigOperators

namespace Histogram

/-! The cell volume is allowed to tend to zero. Its entropy contribution
has to be subtracted before taking a limit. -/

open MeasureTheory Real Filter Topology

variable {A I : ℕ → Type*} [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (I n)]
  [∀ n, MeasurableSingletonClass (I n)] [∀ n, Fintype (I n)]
  {ν : ∀ n, Measure (A n)} [∀ n, IsProbabilityMeasure (ν n)]
  {p : ∀ n, A n → I n → ℝ} {v : ℕ → ℝ}
  {W : ∀ n, A n × I n → ℝ} {H : ℕ → ℝ} {q K L : ℝ}

theorem conditional_limit (hv : ∀ n, 0 < v n)
    (hp : ∀ n x, ∑ i, p n x i = 1)
    (r : ∀ n, Refresh (reference (ν n) (I n) (v n)) (spread (p n) (v n)) q K L (H n))
    (z : ∀ n, Location (reference (ν n) (I n) (v n)) (spread (p n) (v n)) (W n) q K)
    (G : ℝ → ℝ) {s : ℝ}
    (hclip : ∀ t, 0 ≤ t → Tendsto
      (fun n => clipped (reference (ν n) (I n) (v n)) (spread (p n) (v n)) t) atTop (𝓝 (G t)))
    (hfinal : Tendsto G atTop (𝓝 s)) :
    Tendsto (fun n => discrete (ν n) (p n) + log (v n)) atTop (𝓝 s) := by
  have h := histogram_limit r z G hclip hfinal
  simp_rw [fun n => exact_shift (hv n) (hp n) (build (r n) (z n)).integrable_log] at h
  exact h

theorem difference {u w v : ℕ → ℝ} {q a b : ℝ}
    (h0 : Tendsto (fun n => u n + log (v n)) atTop (𝓝 a))
    (h1 : Tendsto (fun n => w n + log (v n)) atTop (𝓝 (b - q * log 2))) :
    Tendsto (fun n => u n - w n) atTop (𝓝 (q * log 2 + a - b)) := by
  have h := h0.sub h1
  rw [show q * log 2 + a - b = a - (b - q * log 2) by ring]
  simpa only [add_sub_add_right_eq_sub] using h

end Histogram
end
