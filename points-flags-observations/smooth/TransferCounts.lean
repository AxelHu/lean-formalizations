import CoupledCounts
import ReferenceCounts

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

namespace Counts

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : ℕ → Set X} {B : ℕ → Set Y} {π : Y → X} {z : ℕ → ℝ}

/-- A coupling with bounded cumulative error and a second moment budget.
Only probabilities of one and two events occur in the hypotheses. -/
structure Reference (ν : Measure Y) (π : Y → X) (μ : Measure X)
    (A : ℕ → Set X) (B : ℕ → Set Y) (z : ℕ → ℝ) : Prop where
  law : MeasurePreserving π ν μ
  events : ∀ n, MeasurableSet (B n)
  scale : ∀ᶠ n in atTop, z n * mean ν B (Finset.range n) = 1
  discrepancy : ∃ K : ℝ, ∀ᶠ n in atTop, errors ν π A B (Finset.range n) ≤ K
  moments : ∃ L : ℝ, ∀ᶠ n in atTop, let I := Finset.range n
            cross ν B I I ≤ mean ν B I * mean ν B I + L * mean ν B I

theorem transfer (hA : ∀ n, MeasurableSet (A n)) (h : Reference ν π μ A B z)
    (hz : ∀ n, 0 ≤ z n) (ht : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun N => ∫ x, ‖hits A z N x - 1‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := h.discrepancy
  obtain ⟨L,hL⟩ := h.moments
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (integral_nonneg fun _ => norm_nonneg _)
  intro ε he
  have ht' : Tendsto (fun n => z n * (L + 2*ε*K)) atTop (𝓝 0) := by
    simpa using ht.mul_const (L + 2*ε*K)
  filter_upwards [h.scale,hK,hL,ht'.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))]
    with n hn hk hl hw
  have h₁ := normalized (ε := ε) h.events hn hl
  have h₂ := comparison hA h.events h.law (Finset.range n) (hz n)
  have h₃ := h₂.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hk (hz n)))
  change z n * (L + 2*ε*K) < ε^2 at hw
  exact h₃.trans_lt ((mul_lt_mul_iff_right₀ (show 0 < 2*ε by positivity)).mp
    (by linarith))

end Counts
end FlagRecovery.Smooth
