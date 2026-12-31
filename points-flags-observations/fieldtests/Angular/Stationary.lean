import Angular.Averages
import Angular.EndpointScores

/-! # One almost sure summability statement for all selected grids -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Angular
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe Readings
open scoped Matrix.Norms.Operator

section FinalClock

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

variable {N : ℕ → ℕ} {β : ℝ} {d : ℕ}

/-- One event for all moving grids and all tolerances. The chosen
stationary test may depend on the path and the accuracy. Its index is
fixed as the observation length tends to infinity. -/
theorem stationary (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ht : Measurable tag) (ha : Measurable tape) (hβ : 0 < β)
    (hN : ∀ᶠ n in atTop, N n + 1 ≤ (n+2)^d)
    (P : ∀ n, Fin (N n) → Probe Ω V V W)
    {T : Ω → Ω} (he : Ergodic T μ) {f : ℕ → Ω → ℝ}
    (hm : ∀ k, Measurable (f k)) (hi : ∀ k, Integrable (f k) μ) :
    ∀ᵐ x ∂μ, ∀ (J : ℕ → Run Ω V W) (K : ℕ → ℕ) (L : ℕ) (C D w : ℝ),
      (∀ᶠ n in atTop, (J n).allowed (P n) (K n)) →
      (∀ᶠ n in atTop, (J n).lag ≤ L) →
      0 ≤ C → (∀ᶠ n in atTop, (K n : ℝ) * block β n ≤ C*n) →
      0 ≤ D → EndsAt J K (beliefs μ tag tape x) x w D →
      (∀ δ : ℝ, 0 < δ → ∃ k, w-δ ≤ (∫ y, f k y ∂μ) ∧
        Rows J K (beliefs μ tag tape x) x β δ (fun t ↦ Orbit.score T (f k) t x)) →
      Tendsto (fun n ↦ totalCost J K (beliefs μ tag tape x) x n / n) atTop (𝓝 0) := by
  filter_upwards [aggregate μ ht ha hβ hN P,
    ae_all_iff.mpr (fun k ↦ Orbit.limit he (hm k) (hi k))] with x hx hu
  intro J K L C D w hj hl hc hk hd hb hs
  apply hx J K C hj hk
  apply of_scores hl hc hk hd hb
  intro δ hδ
  obtain ⟨k,h₁,h₂⟩ := hs δ hδ
  exact ⟨_,_,h₁,hu k,h₂⟩

end FinalClock

end Angular
end
