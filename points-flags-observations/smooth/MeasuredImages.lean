import LabelMeans
import Mathlib.MeasureTheory.Measure.Support

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

namespace Images

variable {X Ω Y : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    [PseudoMetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Ω × X → Y} (hF : Measurable F) (scale : ℝ)

def test (hF : Measurable F) (scale : ℝ) : PairTest Ω X where
  event m := {z | dist (F (z.1.1,z.2)) (F z.1) < Real.exp (-(scale*m))}
  measurable _ := measurableSet_lt
    ((hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).dist
      (hF.comp measurable_fst)) measurable_const

def imageMeasure (F : Ω × X → Y) (η : Measure X) (w : Ω) :=
  η.map (fun x => F (w,x))

variable (η : Measure X)

theorem mass_eq (m : ℕ) (w : Ω) (x : X) :
    (test hF scale).mass η m w x =
      (imageMeasure F η w).real (Metric.ball (F (w,x)) (Real.exp (-(scale*m)))) :=
  by
    have h : Measurable fun y => F (w,y) := hF.comp measurable_prodMk_left
    unfold imageMeasure
    rw [map_measureReal_apply h measurableSet_ball]
    rfl

omit [BorelSpace Y] in
include hF in
theorem typical_support (w : Ω) :
    ∀ᵐ x ∂η, F (w,x) ∈ (imageMeasure F η w).support :=
  ae_of_ae_map (hF.comp measurable_prodMk_left).aemeasurable Measure.support_mem_ae

variable [IsProbabilityMeasure η]

theorem sampled_bounded {w : Ω} {b d : ℝ} (hd : b < d) (W : X → Depth)
    (C : ℕ → FiniteCover X)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂η, ∀ᶠ m in atTop,
      (C m).Covers x ((test hF scale).ball m w x)
        (Real.exp (-(W x).target d b m - ε*m))) :
    ∀ᵐ x ∂η, IsBoundedUnder (· ≤ ·) atTop
      (fun m => -Real.log ((test hF scale).mass η m w x) / m) := by
  have hh := cover_lower (p := fun m x => (W x).target d b m)
    (B := fun m x => (test hF scale).ball m w x) C hc one_pos
  filter_upwards [hh] with x hx
  apply isBoundedUnder_of_eventually_le (a := d+1)
  filter_upwards [hx,eventually_gt_atTop 0] with m hm hm'
  have h := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hm)).mpr hm
  have he : ((W x).cut m : ℝ) ≤ m := by exact_mod_cast (W x).short m
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm')]
  unfold Depth.target at h
  unfold PairTest.mass
  linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hd.le)]
end Images
end FlagRecovery.Smooth
