import ProjectedSeries
import CriticalRate
import MomentContinuity
import PositiveSpread

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory

namespace Projection

variable {E F S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Measure I) [IsProbabilityMeasure p]


open Address Filter Topology

/-- A projection theorem on the product probability space. Three dynamical
    conditions suffice: synchronized contraction with summable rates, a zero
    drift per letter, and unbounded uncentred second moments. The last two
    need only be checked at one common state, not at the requested projection.
    The law has no separation or genericity assumption on the translations. -/
theorem singular_by_moments {ν : Measure F} [ν.IsAddHaarMeasure]
    (hp : ∀ i, 0 < p.real {i}) (A : I → E →ₗ[ℝ] E) (b : I → E)
    {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (small : ∀ i x, ‖A i x‖ ≤ r * ‖x‖)
    (step : S → I → S) (Q : S → E →ₗ[ℝ] F) (unit : ∀ s x, ‖Q s x‖ ≤ ‖x‖)
    (R : S → I → F →ₗ[ℝ] F) (hd : ∀ s i, (R s i).det ≠ 0)
    (comm : ∀ s i x, Q s (A i x) = R s i (Q (step s i) x))
    (g : S → I → ℝ)
    (hg : ∀ s i, g s i = Real.log |(R s i).det| - Real.log (p.real {i}))
    {G C : ℝ} (hG : 0 ≤ G) (bg : ∀ s i, |g s i| ≤ G)
    {d : S → S → ℝ} {e : ℕ → ℝ} (mix : (directions p step).Coupling d e)
    (hC : 0 ≤ C) (lip : ∀ s t i, |g s i - g t i| ≤ C*d s t)
    {base : S} (hc : Tendsto ((directions p step).driftRate g base) atTop (𝓝 0))
    (hv : ∀ R : ℝ, ∃ n, R < (directions p step).rawSecond g base n)
    (s₀ : S) :
    ((iid p).map (coded (affine A b))).map (Q s₀) ⟂ₘ ν := by
  have h₁ := mix.critical hC lip hc
  obtain ⟨K,hK,hf⟩ := mix.second_lip hC hG bg lip h₁
  obtain ⟨a,_,h₂⟩ := mix.limit hK hf base
  have ha := Chain.positive_spread hG bg h₁ h₂ hv
  exact singular_coding p hp A b hr hu small step Q unit R hd comm g hg hG bg h₁ ha h₂ s₀

end Projection
end FlagRecovery.Barrier
