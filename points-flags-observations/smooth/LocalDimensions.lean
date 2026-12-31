import MeasuredImages
import AllRadii

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

namespace Images
open Schedule
variable {X Ω Y : Type} {mX : MeasurableSpace X} [MeasurableSpace Ω]
    [PseudoMetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Ω × X → Y} {scale : ℝ} {η : Measure X} {μ : Measure Ω}
    [IsProbabilityMeasure η] [IsProbabilityMeasure μ] {b d r γ : ℝ} {l u : X → ℝ}

/-- The map is a genuine measurable random map, the output measure is
its pushforward, and both endpoints use all physical radii tending to zero.
The geometric hypotheses concern counts of covering pieces, source cube
masses and collision probabilities.

Parameters b,d,r,l,u are measured in nats per step. For the binary grid
one takes scale = log 2 and multiplies all five physical dimensions by it.
The profile regularity exponent γ is dimensionless. -/
theorem prescribed_dimensions (hF : Measurable F) (hscale : 0 < scale)
    (ℱ : Filtration ℕ mX) (hgen : (⨆ n, ℱ n) = mX)
    (hg : 1 ≤ γ) (hbd : b < d) (hbr : b < r)
    (hl : Measurable l) (hu : Measurable u)
    (htri : ∀ᵐ x ∂η, b ≤ l x ∧ l x ≤ u x ∧ u x ≤ b + (d-b)/γ ∧ u x ≤ r)
    (C : Ω → ℕ → FiniteCover X)
    (hc : ∀ w, ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂η, ∀ᶠ m in atTop,
      (C w m).Covers x ((test hF scale).ball m w x)
        (Real.exp (-(prescribe ℱ η hg b d l u x).target d b m - ε*m)))
    (hs : ∀ᵐ x ∂η, ∃ S : CommonCubes η d,
      (test hF scale).Spreads (prescribe ℱ η hg b d l u x) μ b (r-b) x S) :
    ∀ᵐ w ∂μ, ∀ᵐ x ∂η, HasPair (imageMeasure F η w) (F (w,x)) (l x / scale) (u x / scale) := by
  have hh := (test hF scale).prescribed ℱ hgen hg hbd hbr hl hu htri C hc hs
  filter_upwards [hh] with w hw
  have hb := sampled_bounded hF scale η hbd (prescribe ℱ η hg b d l u) (C w) (hc w)
  have hmap : Measurable fun y => F (w,y) := hF.comp measurable_prodMk_left
  haveI : IsProbabilityMeasure (imageMeasure F η w) := Measure.isProbabilityMeasure_map
    hmap.aemeasurable
  filter_upwards [hw,hb,typical_support hF η w] with x hx hx' hx''
  have hz : ∀ m : ℕ, 0 ≤ -Real.log ((test hF scale).mass η m w x) / m := by
    intro m
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg measureReal_le_one))
      (Nat.cast_nonneg _)
  have he := Endpoints.bounded (isBoundedUnder_of_eventually_ge (Eventually.of_forall hz)) hx'
  rw [hx.1,hx.2] at he
  simp_rw [mass_eq hF scale η] at he
  exact continuous_radii hx'' hscale he

end Images
end FlagRecovery.Smooth
