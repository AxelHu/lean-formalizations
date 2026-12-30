import WalkVariance
import SlopeGain

/-!
Cumulative linear growth of a clipped quadratic until time proportional
to the square of its width. This forces a first absolute moment of the
order of the square root of the elapsed time, conditionally on the start.
-/

noncomputable section
namespace FlagRecovery.SmallBall
open MeasureTheory Set

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {a V L R : ℝ}

namespace Walk
variable (p : Walk μ X a V L)
include p
open Occupation

omit [IsFiniteMeasure μ] in
theorem spent (i h : ℕ) (r : 0 < R) :
    Integrable (fun x => cost R (diff X i h x)) μ :=
  icost r.le (p.measurable i h) (p.integrable i h)

theorem gain (i h : ℕ) {S : Set Ω} (hs : MeasurableSet[p.past i] S)
    (pos : 0 < a) (l : 0 ≤ L) (r : 0 < R) (b : L ≤ R) (wide : 2*(h:ℝ)*V ≤ R^2) :
    a/2 * μ.real S ≤
      (∫ x in S, cost R (diff X i (h+1) x) ∂μ) - ∫ x in S, cost R (diff X i h x) ∂μ := by
  let A := {x | |diff X i h x| ≤ R}
  have vis : MeasurableSet[p.past (i+h)] A := band_measurable R (p.visible i h)
  have ma := p.sub _ A vis
  have ms := p.mono (Nat.le_add_right i h) S hs
  let f := fun x => 2 * clip R (diff X i h x)
  have mf : Measurable[p.past (i+h)] f :=
    measurable_const.mul (mclip R (p.visible i h))
  have ig : Integrable (f * diff X (i+h) 1) μ := by
    refine (p.first _).bdd_mul (c := 4*R) (mf.mono (p.sub _) le_rfl).aestronglyMeasurable ?_
    filter_upwards with x
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [clipped r.le (diff X i h x)]
  have test := p.test_step _ ms mf ig
  have t := p.spent i (h+1) r
  have u := p.spent i h r
  have c := (p.capped (i+h)).indicator ma
  have e := setIntegral_mono_on c.integrableOn (((t.sub u).sub ig).integrableOn)
    (p.sub _ S hs) (fun x _ => by
      simp only [Pi.sub_apply, Pi.mul_apply, f]
      rw [diff_next X i h, Pi.add_apply]
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        exact local_gain l b hx _
      · rw [indicator_of_notMem hx]
        exact tangent r.le _ _)
  erw [setIntegral_indicator ma, integral_sub (t.sub u).integrableOn ig.integrableOn,
    integral_sub t.integrableOn u.integrableOn, test, sub_zero] at e
  have w := p.truncated (i+h) (ms.inter vis)
  refine le_trans ?_ (w.trans e)
  have g : μ.real S ≤ 2 * μ.real (S ∩ A) := p.central i h hs r wide
  linarith only [mul_le_mul_of_nonneg_left g pos.le]

theorem accumulated (i h : ℕ) {S : Set Ω} (hs : MeasurableSet[p.past i] S)
    (pos : 0 < a) (v : 0 < V) (l : 0 ≤ L) (r : 0 < R) (b : L ≤ R)
    (wide : 2*(h:ℝ)*V ≤ R^2) :
    h * (a/2) * μ.real S ≤ ∫ x in S, cost R (diff X i h x) ∂μ := by
  induction h with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact integral_nonneg fun _ => positive r.le _
  | succ h ih =>
    rw [Nat.cast_succ] at wide ⊢
    have w : 2*(h:ℝ)*V ≤ R^2 := by linarith only [wide,v]
    linarith only [p.gain i h hs pos l r b w, ih w]

theorem spread (i h : ℕ) {S : Set Ω} (hs : MeasurableSet[p.past i] S)
    (pos : 0 < a) (v : 0 < V) (l : 0 ≤ L) (r : 0 < R) (b : L ≤ R)
    (wide : 2*(h:ℝ)*V ≤ R^2) :
    h * (a/2) * μ.real S ≤ (4*R) * ∫ x in S, |diff X i h x| ∂μ := by
  rw [← integral_const_mul]
  refine (p.accumulated i h hs pos v l r b wide).trans ?_
  exact integral_mono (p.spent i h r).integrableOn
    ((p.integrable i h).abs.const_mul _).integrableOn (fun _ => linear r.le _)

end Walk
end FlagRecovery.SmallBall
