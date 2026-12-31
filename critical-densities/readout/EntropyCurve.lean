import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! ### ReadShape -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! A regular chart at the apparent singularity of the normal formula. -/

open Real MeasureTheory Filter Topology Set

namespace Shape

def density (t : ℝ) := (1 / √(2*π)) * exp (-(t^2)/2)

def localAverage (t : ℝ) := ∫ s in (0:ℝ)..1, density (t*s)

def slope (t : ℝ) := ∫ s in (0:ℝ)..1, -t * s ^ 2 * density (t*s)

def phi (t : ℝ) := 1/2 + ∫ s in (0:ℝ)..t, density s

def value (t : ℝ) := density t - t/2 + (1+t^2) * localAverage t

lemma quotient {t : ℝ} (ht : t ≠ 0) :
    localAverage t = (phi t - 1/2) / t := by
  unfold localAverage phi
  rw [intervalIntegral.integral_comp_mul_left density ht, mul_zero, mul_one, smul_eq_mul]
  ring

lemma even (t : ℝ) : localAverage (-t) = localAverage t := by
  simp only [localAverage, density, neg_mul, neg_sq]

theorem classical_formula {t : ℝ} (ht : t ≠ 0) :
    value t = density t - t * phi (-t) + (phi t - 1/2) / t := by
  have h1 := (eq_div_iff (neg_ne_zero.mpr ht)).mp (quotient (neg_ne_zero.mpr ht))
  rw [even] at h1
  rw [← quotient ht]
  unfold value
  linear_combination -t * h1

lemma average_deriv (f g : ℝ → ℝ → ℝ)
    (hf : ∀ t, Continuous (f t))
    (hg : Continuous (Function.uncurry g))
    (hd : ∀ t s, HasDerivAt (fun y => f y s) (g t s) t)
    (t : ℝ) :
    HasDerivAt (fun x => ∫ s in (0:ℝ)..1, f x s) (∫ s in (0:ℝ)..1, g t s) t := by
  have hc := (isCompact_Icc (a := t-1) (b := t+1)).prod
    (isCompact_uIcc (a := (0:ℝ)) (b := 1))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  have hcont : Continuous (g t) :=
    hg.comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => C)
    (Icc_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith))
    (Eventually.of_forall (fun y => (hf y).aestronglyMeasurable))
    ((hf t).intervalIntegrable _ _) hcont.aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_).2
  · exact Eventually.of_forall fun s hs y hy => hC (y,s) ⟨hy,uIoc_subset_uIcc hs⟩
  · exact Eventually.of_forall fun s _ y _ => hd y s

lemma density_deriv (t : ℝ) : HasDerivAt density (-t * density t) t := by
  have h := (hasDerivAt_id' t).pow 2
  have k := ((h.neg.div_const 2).exp).const_mul (1 / √(2*π))
  unfold density
  convert k using 1
  norm_num [Pi.neg_apply, Pi.pow_apply]
  ring

end Shape

end CriticalReadout
end

/-! ### ReadCurvature -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! The origin is treated without dividing two quantities tending to zero. -/

open Real MeasureTheory
namespace Shape

lemma local_deriv (t : ℝ) : HasDerivAt localAverage (slope t) t := by
  refine average_deriv (fun y s => density (y*s)) (fun y s => -y * s ^ 2 * density (y*s))
    (by intro y; unfold density; fun_prop)
    (by unfold Function.uncurry density; fun_prop) ?_ t
  intro y s
  have h := (density_deriv (y*s)).comp y ((hasDerivAt_id' y).mul_const s)
  convert h using 1
  ring

lemma local_zero : localAverage 0 = density 0 := by
  simp only [localAverage, zero_mul, intervalIntegral.integral_const, sub_zero, one_smul]

lemma slope_zero : slope 0 = 0 := by
  simp [slope]

lemma slope_deriv : HasDerivAt slope (-(density 0)/3) 0 := by
  let g (t s : ℝ) := (-s^2 + t^2*s^4) * density (t*s)
  have h : HasDerivAt slope (∫ s in (0:ℝ)..1, g 0 s) 0 := by
    refine average_deriv (fun t s => -t * s ^ 2 * density (t*s)) g
      (by intro y; unfold density; fun_prop)
      (by unfold Function.uncurry g density; fun_prop) ?_ 0
    intro y s
    have hd := (density_deriv (y*s)).comp y ((hasDerivAt_id' y).mul_const s)
    have he := ((hasDerivAt_id' y).neg.mul_const (s^2)).fun_mul hd
    unfold g
    convert he using 1
    simp only [Function.comp_apply, Pi.neg_apply]
    ring
  have heq : ∀ s, g 0 s = (-density 0)*s^2 := by
    intro s
    unfold g
    rw [zero_mul]
    ring
  simp_rw [heq] at h
  rw [intervalIntegral.integral_const_mul, integral_pow] at h
  convert h using 1
  norm_num
  ring

lemma value_deriv (t : ℝ) :
    HasDerivAt value
      (-t*density t - 1/2 + (2*t) * localAverage t + (1+t^2)*slope t) t := by
  have ha := (density_deriv t).sub ((hasDerivAt_id' t).div_const 2)
  have hb := (((hasDerivAt_id' t).pow 2).const_add 1).mul (local_deriv t)
  convert ha.add hb using 1
  norm_num
  ring

theorem first : deriv value 0 = -(1/2 : ℝ) := by
  rw [(value_deriv _).deriv, slope_zero]
  ring

theorem curvature : deriv (deriv value) 0 = 2/(3*√(2*π)) := by
  have he : deriv value = fun t =>
      -t*density t - 1/2 + (2*t) * localAverage t + (1+t^2)*slope t :=
    funext fun t => (value_deriv t).deriv
  have x := hasDerivAt_id' (0:ℝ)
  have ha := (x.neg.fun_mul (density_deriv 0)).sub_const (1/2)
  have hb := (x.const_mul 2).fun_mul (local_deriv 0)
  have hc := ((x.pow 2).const_add 1).fun_mul slope_deriv
  rw [he]
  refine Eq.trans ((ha.add hb).add hc).deriv ?_
  rw [local_zero, slope_zero]
  norm_num [density, Pi.neg_apply, Pi.pow_apply]
  ring

end Shape

end CriticalReadout
end
