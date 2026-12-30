import RareEvent

/-!
A gain on the deficient cells cannot be paid for by the losses
elsewhere. The two estimates need only hold on a common surviving
event. This argument does not normalize after deletion.
-/

noncomputable section
namespace FlagRecovery.Gain
open MeasureTheory Set Real

theorem at_point {x y g η δ r : ℝ} (nn : 0 ≤ x) (gp : 0 < g) (up : g ≤ η)
    (dp : 0 ≤ δ) (gain : min (x+g) (1-η) ≤ y+r)
    (floor : min x (1-δ) ≤ y+r) :
    g * (1-2*η-x) ≤ y-x + δ + max (x-1) 0 + r := by
  rcases le_total x (1-2*η) with small|large
  · rw [min_eq_left (by linarith)] at gain
    have b : g * (1-2*η-x) ≤ g := mul_le_of_le_one_right gp.le (by linarith)
    linarith only [b, gain, dp, le_max_right (x-1) 0]
  have h := mul_nonpos_of_nonneg_of_nonpos gp.le (sub_nonpos.mpr large)
  rcases le_total x (1-δ) with small|big
  · rw [min_eq_left small] at floor
    linarith only [h,dp,floor,le_max_right (x-1) 0]
  rw [min_eq_right big] at floor
  linarith only [h,floor,le_max_left (x-1) 0]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x y : Ω → ℝ} {g η δ ε : ℝ}

def tail (x : Ω → ℝ) (u : Ω) := max (x u-1) 0

theorem mean (hx : Integrable x μ) (hy : Integrable y μ) (nn : ∀ u, 0 ≤ x u)
    (yn : ∀ u, 0 ≤ y u) (gp : 0 < g) (up : g ≤ η) (dp : 0 ≤ δ)
    (ep : 0 ≤ ε) {E : Set Ω} (me : MeasurableSet E)
    (gain : ∀ u ∉ E, min (x u+g) (1-η) ≤ y u+ε)
    (floor : ∀ u ∉ E, min (x u) (1-δ) ≤ y u+ε) :
    g * (1-2*η-∫ u, x u ∂μ) ≤
      (∫ u, y u ∂μ) - (∫ u, x u ∂μ) + δ + (∫ u, tail x u ∂μ) + ε + μ.real E := by
  have ht : Integrable (tail x) μ := (hx.sub (integrable_const _)).sup (integrable_const _)
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator me
  have out := ((hy.sub hx).add (integrable_const δ)).add ht
  have ineq := integral_mono (((integrable_const (1-2*η)).sub hx).const_mul g)
    ((out.add (integrable_const ε)).add hi) (by
      intro u
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [add_assoc _ ε]
      apply at_point (nn u) gp up dp
      · by_cases eu : u ∈ E
        · rw [indicator_of_mem eu]
          linarith only [yn u, ep, up, gp, min_le_right (x u+g) (1-η)]
        rw [indicator_of_notMem eu, add_zero]
        exact gain u eu
      · by_cases eu : u ∈ E
        · rw [indicator_of_mem eu]
          linarith only [yn u, ep, dp, min_le_right (x u) (1-δ)]
        rw [indicator_of_notMem eu, add_zero]
        exact floor u eu)
  rw [integral_add' (out.add (integrable_const ε)) hi, integral_add' out (integrable_const ε),
    integral_add' ((hy.sub hx).add (integrable_const δ)) ht,
    integral_add' (hy.sub hx) (integrable_const δ), integral_sub' hy hx,
    integral_indicator me, setIntegral_const] at ineq
  simp only [Pi.sub_apply, integral_const_mul, integral_sub (integrable_const _) hx,
    integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at ineq
  exact ineq

end FlagRecovery.Gain
