import ConditionalWindow
import BlockVisits

/-! Passing from conditional second and fourth moments on fixed
blocks to the hypotheses with a truncated second moment. -/

noncomputable section
namespace FlagRecovery.SmallBall
open MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {D : Ω → ℝ} {v C L : ℝ}

omit [IsFiniteMeasure μ] in
theorem fourth_to_cap (wide : 2*C ≤ v * L^2) (l : 0 < L)
    (md : Measurable D) (s : Integrable (fun x => D x ^ 2) μ)
    (f : Integrable (fun x => D x ^ 4) μ)
    (low : (fun _ => v) ≤ᵐ[μ] μ[fun x => D x ^ 2 | m])
    (high : μ[fun x => D x ^ 4 | m] ≤ᵐ[μ] (fun _ => C)) :
    (fun _ => v/2) ≤ᵐ[μ] μ[fun x => min (D x ^ 2) (L^2) | m] := by
  let Q := fun x => min (D x ^ 2) (L^2)
  have iq : Integrable Q μ := by
    refine s.mono' (((md.pow_const 2).min measurable_const).aestronglyMeasurable) ?_
    filter_upwards with x
    unfold Q
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
    exact min_le_left _ _
  have cmp := condExp_mono (m := m) (s.smul (L^2)) ((iq.smul (L^2)).add f) (by
    filter_upwards with x
    simp only [Q,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    rcases le_total (D x ^ 2) (L^2) with g|g
    · rw [min_eq_left g]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right g]
      nlinarith only [mul_le_mul_of_nonneg_right g (sq_nonneg (D x)), sq_nonneg (L^2)])
  filter_upwards [low,high,cmp,condExp_add (iq.smul (L^2)) f m,
    condExp_smul (μ := μ) (L^2) Q m, condExp_smul (μ := μ) (L^2) (fun x => D x^2) m]
    with x lo hi c a q r
  rw [r,a,Pi.add_apply,q,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at c
  apply le_of_mul_le_mul_left _ (pow_pos l 2)
  change L^2 * (v/2) ≤ L^2 * μ[Q | m] x
  linarith only [wide,hi,c,mul_le_mul_of_nonneg_left lo (sq_nonneg L)]

theorem fourth_to_square (hm : m ≤ m₀) (s : Integrable (fun x => D x ^ 2) μ)
    (f : Integrable (fun x => D x ^ 4) μ)
    (high : μ[fun x => D x ^ 4 | m] ≤ᵐ[μ] (fun _ => C)) :
    μ[fun x => D x ^ 2 | m] ≤ᵐ[μ] (fun _ => C+1) := by
  have one := integrable_const (μ := μ) (1:ℝ)
  have cmp := condExp_mono (m := m) s (f.add one) (by
    filter_upwards with x
    rw [Pi.add_apply]
    nlinarith only [sq_nonneg ((D x)^2-1),sq_nonneg (D x)])
  filter_upwards [high,cmp,condExp_add f one m] with x h c e
  rw [e,Pi.add_apply,condExp_const hm] at c
  exact c.trans (add_le_add h le_rfl)

end FlagRecovery.SmallBall
