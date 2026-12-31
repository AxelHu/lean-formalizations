import MarkedReturns
import Mathlib.Probability.Martingale.Convergence

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {B E : Set Ω}

def posterior (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (B : Set Ω) (n : ℕ) (x : Ω) : ℝ :=
  μ[B.indicator (fun _ => (1 : ℝ)) | ℱ n] x

theorem posterior_limit (hB : MeasurableSet[⨆ n, ℱ n] B) :
    ∀ᵐ x ∂μ, x ∈ B → Tendsto (fun n => posterior μ ℱ B n x) atTop (𝓝 1) := by
  have hle : ⨆ n, ℱ n ≤ mΩ := iSup_le (fun n => ℱ.le n)
  have h : Integrable (B.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator (hle _ hB)
  filter_upwards [h.tendsto_ae_condExp (ℱ := ℱ) (stronglyMeasurable_const.indicator hB)]
    with x hx hxB
  rwa [indicator_of_mem hxB] at hx

theorem zero_of_losses {δ : ℝ} (hd : 0 < δ) (hB : MeasurableSet[⨆ n, ℱ n] B)
    (hl : ∀ᵐ x ∂μ, x ∈ B → ∃ᶠ n in atTop, δ ≤ 1 - posterior μ ℱ B n x) :
    μ B = 0 := by
  have hn : ∀ᵐ x ∂μ, x ∉ B := by
    filter_upwards [hl, posterior_limit (μ := μ) hB] with x hx hx' hxB
    have he := (hx' hxB).eventually (lt_mem_nhds (show 1 - δ < 1 by linarith))
    obtain ⟨n,hn,hhi⟩ := ((hx hxB).and_eventually he).exists
    linarith
  simpa using ae_iff.mp hn

theorem zero_of_marked_losses {T : Ω → Ω} {G : ℕ → Ω → ℝ}
    {δ : ℝ} (hd : 0 < δ) (hB : MeasurableSet[⨆ n, ℱ n] B)
    (hm : ∀ᵐ x ∂μ, ∀ k : ℕ, ∃ᶠ n in atTop, (k : ℝ) < G n x ∧ T^[n] x ∈ E)
    (hl : ∀ᵐ x ∂μ, x ∈ B → ∃ k : ℕ, ∀ᶠ n in atTop,
      (k : ℝ) < G n x → T^[n] x ∈ E → δ ≤ 1 - posterior μ ℱ B n x) :
    μ B = 0 := by
  apply zero_of_losses hd hB
  filter_upwards [hm,hl] with x hx hx' hxB
  obtain ⟨k,hk⟩ := hx' hxB
  exact ((hx k).and_eventually hk).mono fun _ h => h.2 h.1.1 h.1.2

end FlagRecovery.Smooth
