import TSHomogeneousArea
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace ThinSums.Homogeneous

open scoped Pointwise

def disc (u : ℝ) : Set (ℝ × ℝ) := {p | p.1^2 + p.2^2 < u}

def deformedDisc (a u : ℝ) : Set (ℝ × ℝ) := {p |
  p.1^2+p.2^2 ≤ 2*u ∧ normSq a p.1 p.2 ≤ u}

theorem disc_area (u : ℝ) (hu : 0 ≤ u) :
    volume (disc u) = ENNReal.ofReal (u*π) := by
  have h : Complex.measurableEquivRealProd ⁻¹' disc u =
      Metric.ball (0:ℂ) (√u) := by
    ext z
    rw [mem_preimage, Metric.mem_ball, dist_zero_right, lt_sqrt (norm_nonneg _),
      Complex.sq_norm, Complex.normSq_apply]
    change z.re^2 + z.im^2 < u ↔ _
    simp only [sq]
  have hm : MeasurableSet (disc u) :=
    (isOpen_lt (show Continuous (fun p : ℝ × ℝ => p.1^2+p.2^2) by fun_prop)
      (continuous_const (y := u))).measurableSet
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet,
      h, Complex.volume_ball, ← ENNReal.ofReal_pow (sqrt_nonneg _),
      sq_sqrt hu, ENNReal.ofReal_mul hu, ENNReal.coe_nnreal_eq, NNReal.coe_real_pi]

theorem scale_subset (a u : ℝ) (hu : 0 ≤ u) :
    (√u) • region (a*u) ⊆ deformedDisc a u := by
  rintro _ ⟨⟨x,y⟩, hx, rfl⟩
  change (√u*x)^2+(√u*y)^2 ≤ 2*u ∧ normSq a (√u*x) (√u*y) ≤ u
  have hx1 : x^2 + y^2 ≤ 2 := hx.1
  have hx2 : normSq (a*u) x y ≤ 1 := hx.2
  rw [mul_pow, mul_pow, scale_norm, sq_sqrt hu]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx1 hu]
  · exact mul_le_of_le_one_right hu hx2

/-- The gain holds on every nonempty open-ball slice, with its own
    smaller perturbation parameter. -/
theorem slice_gain {a u : ℝ} (ha : 0 < a) (hb : a ≤ 1/1000000)
    (hu : 0 < u) (hu' : u ≤ 1) :
    volume (disc u) < volume (deformedDisc a u) := by
  apply lt_of_lt_of_le _ (measure_mono (scale_subset a u hu.le))
  have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by rw [Module.finrank_prod]; simp
  rw [disc_area u hu.le, Measure.addHaar_smul_of_nonneg volume (sqrt_nonneg _),
    h2, sq_sqrt hu.le]
  have hp := parameter_area (a*u) (by positivity) ((mul_le_of_le_one_right ha.le hu').trans hb)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hp (show 0 ≤ ENNReal.ofReal u from bot_le))
  rw [← ENNReal.ofReal_mul hu.le]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  have hx : 0 < u*π*(3*(a*u)^2/50) := by positivity
  linarith

end ThinSums.Homogeneous
