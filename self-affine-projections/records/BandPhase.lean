import BandExpansion

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Band
open scoped ComplexConjugate
variable {Ξ Z : Type*} [MeasurableSpace Ξ] [MeasurableSpace Z]
  {μ : Measure Ξ} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Constant displacement within a piece factors as a scalar phase in
frequency space. The frequency cutoff is included in μ, the chart cutoff in ν. -/
def displaced (f : Ξ → ℂ) (a : Ξ → Z → ℂ) (p : Ξ × Z) := f p.1 * a p.1 p.2

def phaseDiff (a b : Ξ → Z → ℂ) (x : Ξ) (z : Z) := a x z * conj (b x z)

theorem cost_eq (f g : Ξ → ℂ) (a b : Ξ → Z → ℂ)
    (hint : Integrable (pair (displaced f a) (displaced g b)) (μ.prod ν)) :
    cost (μ.prod ν) (displaced f a) (displaced g b) =
    ∫ x, term ν f g (phaseDiff a b) x ∂μ := by
  have h : Integrable
      (fun p => (pair (displaced f a) (displaced g b) p).re) (μ.prod ν) :=
    hint.re
  unfold cost
  rw [integral_prod _ h]
  apply integral_congr_ae
  filter_upwards [hint.prod_right_ae] with x hx
  change (∫ z, RCLike.re (pair (displaced f a) (displaced g b) (x, z)) ∂ν) = _
  rw [integral_re hx]
  unfold term
  change Complex.re _ = Complex.re _
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [pair, displaced, phaseDiff, map_mul]
  ring

end Band
end FlagRecovery.Records
