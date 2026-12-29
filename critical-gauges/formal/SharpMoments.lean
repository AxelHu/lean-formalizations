import SharpScales
import Mathlib.Probability.StrongLaw

/-!
## The stationary second moment estimates

The Borel-Cantelli argument needs identical one-time laws only. Neither
independence nor stationarity of higher-dimensional distributions is used.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem square_tail {D : ℕ → Ω → ℝ} (same : ∀ n, IdentDistrib (D n) (D 0) μ μ)
    (sq : Integrable (fun x => (D 0 x)^2) μ) (ε : ℝ) (he : 0 < ε) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (D n x)^2 ≤ n * ε := by
  letI : MeasureSpace Ω := {volume := μ}
  let X (n : ℕ) (x : Ω) := (D n x)^2 / ε
  have hint : Integrable (X 0) μ := sq.div_const _
  have nn : 0 ≤ X 0 := fun x => div_nonneg (sq_nonneg _) he.le
  have base := tsum_prob_mem_Ioi_lt_top hint nn
  have fin : (∑' n : ℕ, μ {x | X n x ∈ Set.Ioi (n:ℝ)}) < ∞ := by
    convert base using 2
    ext1 n
    exact ((same n).comp (show Measurable (fun y : ℝ => y^2 / ε) by fun_prop)).measure_mem_eq
      measurableSet_Ioi
  filter_upwards [ae_eventually_notMem fin.ne] with x hx
  filter_upwards [hx] with n hn
  exact (div_le_iff₀ he).mp (not_lt.mp hn)

theorem ae_sqrt_small {D : ℕ → Ω → ℝ} (same : ∀ n, IdentDistrib (D n) (D 0) μ μ)
    (sq : Integrable (fun x => (D 0 x)^2) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => |D n x| / Real.sqrt n) atTop (𝓝 0) := by
  have all := ae_all_iff.2 (fun k : ℕ =>
    square_tail same sq (1 / ((k:ℝ) + 1)) (by positivity))
  filter_upwards [all] with x hx
  have small : Tendsto (fun n : ℕ => (D n x)^2 / n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
    filter_upwards [hx k, eventually_gt_atTop 0] with n h hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (D n x)^2 / n)]
    exact ((div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
      (by rw [mul_comm]; exact h)).trans_lt hk
  have s := small.sqrt
  simpa only [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_zero] using s

theorem ae_scale_small {D : ℕ → Ω → ℝ} (same : ∀ n, IdentDistrib (D n) (D 0) μ μ)
    (sq : Integrable (fun x => (D 0 x)^2) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => |D n x| / iteratedScale n) atTop (𝓝 0) := by
  filter_upwards [ae_sqrt_small same sq] with x h
  have b := h.mul sqrt_small
  rw [zero_mul] at b
  refine b.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

end FlagRecovery.Barrier.Passage.Sharp
end
