import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace ThinSums

/-- Integrate the radial Jacobian up to the square root of the given bound. -/
lemma disc_ray {B : Set (ℝ × ℝ)} {t r : ℝ} (hr : 0 ≤ r)
    (h : ∀ d ∈ Ioc 0 (√r), polarCoord.symm (d,t) ∈ B) :
    ENNReal.ofReal (r / 2) ≤ ∫⁻ d in Ioi (0:ℝ), ENNReal.ofReal d •
      B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm (d,t)) := by
  have hi : IntegrableOn (fun d : ℝ => d) (Ioc 0 (√r)) volume :=
    continuous_id.integrableOn_Ioc
  have he : (∫ d in Ioc (0:ℝ) (√r), d) = r / 2 := by
    rw [← intervalIntegral.integral_of_le (sqrt_nonneg _), integral_id, sq_sqrt hr]
    ring
  calc
    _ = ∫⁻ d in Ioc (0:ℝ) (√r), ENNReal.ofReal d := by
      rw [← he]
      exact ofReal_integral_eq_lintegral_ofReal hi
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => hx.1.le)
    _ ≤ ∫⁻ d in Ioc (0:ℝ) (√r), ENNReal.ofReal d •
          B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm (d,t)) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro d hd
      rw [Set.indicator_of_mem (h d hd)]
      simp
    _ ≤ _ := lintegral_mono_set Ioc_subset_Ioi_self

/-- Common area lower bound from a continuous squared radial function.
    Only containment in B is assumed, and its boundary need not be smooth. -/
theorem radial_area {B : Set (ℝ × ℝ)} (hB : MeasurableSet B)
    (r : ℝ → ℝ) (hc : Continuous r) (hr : ∀ t, 0 ≤ r t)
    (h : ∀ t, ∀ d ∈ Ioc 0 (√(r t)), polarCoord.symm (d,t) ∈ B) :
    ENNReal.ofReal (∫ t in (-π)..π, r t / 2) ≤ volume B := by
  let F : ℝ × ℝ → ℝ≥0∞ := B.indicator 1
  let L : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal p.1 • F (polarCoord.symm p)
  have hF : Measurable F :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator hB
  have hL : Measurable L := by
    simp only [L, smul_eq_mul]
    apply Measurable.mul measurable_fst.ennreal_ofReal
    apply hF.comp
    change Measurable (fun p : ℝ × ℝ => (p.1 * cos p.2, p.1 * sin p.2))
    fun_prop
  have he : volume B =
      ∫⁻ t in Ioo (-π) π, ∫⁻ d in Ioi (0:ℝ), L (d,t) := by
    rw [← lintegral_indicator_one hB, ← lintegral_comp_polarCoord_symm, polarCoord_target]
    change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, L p ∂(volume.prod volume)) = _
    rw [← Measure.prod_restrict, lintegral_prod_symm' L hL]
  have hcon : Continuous (fun t => r t / 2) := hc.div_const _
  have hf (t : ℝ) : 0 ≤ r t / 2 := div_nonneg (hr t) (by norm_num)
  rw [he, intervalIntegral.integral_of_le (by linarith [pi_pos]), restrict_Ioo_eq_restrict_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal hcon.integrableOn_Ioc
    (Filter.Eventually.of_forall hf)]
  exact lintegral_mono fun t => disc_ray (hr t) (h t)

end ThinSums
