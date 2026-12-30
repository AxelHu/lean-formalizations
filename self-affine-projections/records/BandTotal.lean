import BandLocalization
import BandPhase

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Band
open Finset
variable {ι Ξ Z : Type*} [MeasurableSpace Ξ] [MeasurableSpace Z]

/-- Single band estimate. The right side separates transverse and phase
savings, the within-neighbour freezing error and the discarded kernel tail.
No triangle inequality over distant Fourier amplitudes is assumed. -/
theorem total (μ : Measure Ξ) (ν : Measure Z)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : Finset ι) (nb : ι → Finset ι)
    {near : ι → ι → Prop} [DecidableRel near] {m M : ι → ℝ}
    (u : ι → Ξ × Z → ℂ) (f : ι → Ξ → ℂ) (a : ι → Ξ → Z → ℂ)
    {A D F L ε δ : ℝ}
    (hn : ∀ i ∈ s, nb i ⊆ s) (hm : ∀ i ∈ s, 0 < m i)
    (hM : ∀ i ∈ s, m i ≤ M i) (budget : (∑ i ∈ s, M i) ≤ 1)
    (major : ∀ i ∈ s, (∑ j ∈ nb i, M j) ≤ A)
    (vertical : ∀ i ∈ s, (∑ j ∈ nb i with near i j, m j) ≤ A * D ^ 2)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hF : 0 ≤ F) (hL : 0 < L)
    (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (bounded : ∀ i ∈ s, ∀ p, ‖u i p‖ ≤ m i)
    (amp : ∀ i ∈ s, ∀ p, ‖displaced (f i) (a i) p‖ ≤ m i)
    (small : ∀ i ∈ s, ∀ p, ‖u i p - displaced (f i) (a i) p‖ ≤ ε * m i)
    (hi₁ : ∀ i ∈ s, ∀ j ∈ s, Integrable (pair (u i) (u j)) (μ.prod ν))
    (hi₂ : ∀ i ∈ s, ∀ j ∈ nb i, Integrable
      (pair (displaced (f i) (a i)) (displaced (f j) (a j))) (μ.prod ν))
    (tail : ∀ i ∈ s, ∀ j ∈ s, j ∉ nb i → cost (μ.prod ν) (u i) (u j) ≤ δ * m i * m j)
    (h₂ : ∀ i ∈ s, Integrable (fun x => ‖f i x‖ ^ 2) μ)
    (localEnergy : ∀ i ∈ s, (∫ x, ‖f i x‖ ^ 2 ∂μ) ≤ L * m i * M i)
    (oscillation : ∀ i ∈ s, ∀ j ∈ nb i, ∀ᵐ x ∂μ,
       ‖∫ z, phaseDiff (a i) (a j) x z ∂ν‖ ≤ if near i j then 1 else F) :
    (∫ p, ‖∑ i ∈ s, u i p‖ ^ 2 ∂μ.prod ν) ≤
      L * A * (D + F) + (μ.prod ν).real Set.univ * (2 * ε) * A + δ := by
  let E := (μ.prod ν).real Set.univ * (2 * ε)
  let b (i j : ι) := ∫ x, term ν (f i) (f j) (phaseDiff (a i) (a j)) x ∂μ
  have hε : 0 ≤ E := mul_nonneg measureReal_nonneg (by positivity)
  have close : ∀ i ∈ s, ∀ j ∈ nb i, cost (μ.prod ν) (u i) (u j) ≤ b i j + E * m i * m j := by
    intro i hi j hj
    have hj' := hn i hi hj
    have h := freeze (hm i hi).le he (bounded j hj') (amp i hi)
      (small i hi) (small j hj') (hi₁ i hi j hj') (hi₂ i hi j hj)
    rw [cost_eq _ _ _ _ (hi₂ i hi j hj)] at h
    unfold b E
    simpa only [mul_assoc] using h
  have hcoarse : ∀ i ∈ s, (∑ j ∈ nb i, m j) ≤ A :=
    fun i hi => (sum_le_sum (fun j hj => hM j (hn i hi hj))).trans (major i hi)
  rw [expansion s u hi₁]
  apply (localize s nb (fun i j => cost (μ.prod ν) (u i) (u j)) b hn
    (fun i hi => (hm i hi).le) ((sum_le_sum hM).trans budget) hcoarse hA hε hd tail close).trans
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  exact moving_band μ ν s nb (near := near) f (fun i j => phaseDiff (a i) (a j))
    hn hm hM budget major vertical hA hD hF hL h₂ localEnergy oscillation

end Band
end FlagRecovery.Records
