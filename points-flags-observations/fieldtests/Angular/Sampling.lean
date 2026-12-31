import Angular.Grid
import Angular.Choices

/-! # Moving grids chosen after the observations -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Angular
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe Readings
open scoped Matrix.Norms.Operator

section Select

variable {Ω V W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSingletonClass V] [MeasurableSingletonClass W]
    [Countable V] [Countable W]
    {R : Ω → V} {Z : Ω → W} {x : Ω} {ρ : Measure Ω}

variable {A M : Type*} [MeasurableSpace A] [MeasurableSpace M]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {i j : ℕ}
    {tag : Ω → M} {tape : Ω → ℕ → A}

variable [StandardBorelSpace Ω] [Nonempty Ω]

def beliefs (μ : Measure Ω) [IsProbabilityMeasure μ] (tag : Ω → M) (tape : Ω → ℕ → A)
    (x : Ω) (i : ℕ) := belief μ tag tape i x

instance (μ : Measure Ω) [IsProbabilityMeasure μ] (tag : Ω → M) (tape : Ω → ℕ → A)
    (x : Ω) (i : ℕ) : IsProbabilityMeasure (beliefs μ tag tape x i) := by
  unfold beliefs
  infer_instance

theorem selected (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ht : Measurable tag) (ha : Measurable tape)
    {N : ℕ → ℕ} (P : ∀ n, Fin (N n) → Probe Ω V V W) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ (J : Run Ω V W) (K : ℕ), J.allowed (P n) K →
      ∀ j < K, J.Passed (beliefs μ tag tape x) x (priceAt n (N n)) j := by
  filter_upwards [simultaneous μ ht ha P] with x hx
  filter_upwards [hx] with n hn
  intro J K h j hj
  obtain ⟨i,hi⟩ := h j hj
  change (J.probe j).ok μ tag tape (priceAt n (N n)) x
  rw [hi]
  exact hn i

end Select

section Window

variable {Ω V W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSingletonClass V] [MeasurableSingletonClass W]
    [Countable V] [Countable W]
    {R : Ω → V} {Z : Ω → W} {x : Ω} {ρ : Measure Ω}

variable {A M : Type*} [MeasurableSpace A] [MeasurableSpace M]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {i j : ℕ}
    {tag : Ω → M} {tape : Ω → ℕ → A}

variable [StandardBorelSpace Ω] [Nonempty Ω]

open Finset

/-- All choices, including the class of offsets, number of rows, lag,
scores and bounds, are inside the almost-sure event. -/
theorem angular_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ht : Measurable tag) (ha : Measurable tape)
    {N : ℕ → ℕ} (P : ∀ n, Fin (N n) → Probe Ω V V W) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ (J : Run Ω V W) (K : ℕ), J.allowed (P n) K →
      ∀ (S : ℕ → ℝ) (B e : ℝ), let b := beliefs μ tag tape x
      (∀ j < J.lag, -B ≤ J.surprise b x j - S j) →
      (∀ j < J.lag, J.surprise b x (K+j) - S (K+j) ≤ B) →
      (∀ j < K, J.overhang b x j ≤ e) →
      (∀ j < K, S (j+J.lag)-S j-e ≤ J.advance b x j) →
      (∀ j < K, J.predict b x j ≤ e) →
      (∑ j ∈ range K, J.charge b x j) ≤ 4*J.lag*B + K*(5*e+3*priceAt n (N n)) := by
  filter_upwards [selected μ ht ha P] with x hx
  filter_upwards [hx] with n hn
  intro J K h S B e
  exact J.finite (beliefs μ tag tape x) x S (price_nn _ _) (hn J K h)

theorem angular_sum (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ht : Measurable tag) (ha : Measurable tape)
    {N : ℕ → ℕ} (P : ∀ n, Fin (N n) → Probe Ω V V W) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ (J : Run Ω V W) (K : ℕ), J.allowed (P n) K →
      ∀ (S : ℕ → ℝ) (B : ℝ), let b := beliefs μ tag tape x
      (∀ j < J.lag, -B ≤ J.surprise b x j - S j) →
      (∀ j < J.lag, J.surprise b x (K+j) - S (K+j) ≤ B) →
      (∑ j ∈ range K, J.charge b x j) ≤
        4*J.lag*B + ∑ j ∈ range K, J.bill b x S (priceAt n (N n)) j := by
  filter_upwards [selected μ ht ha P] with x hx
  filter_upwards [hx] with n hn
  intro J K h S B
  exact J.account (beliefs μ tag tape x) x S (price_nn _ _) (hn J K h)

end Window

end Angular
end
