import Thickness.Overlap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Translating a linear witness into an input-output volume estimate -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Thickness

section HaarBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {T U : E → E} {r c L : ℝ}

theorem factor (L : ℝ) (hL : 0 < L) (D : ℝ) (hD : 0 < D) (d : ℕ) :
    exp (-((d:ℝ)*log (3*L) - log D)) * (3*L)^d = D := by
  rw [neg_sub,exp_sub,exp_nat_mul,exp_log (by positivity : 0 < 3*L),exp_log hD]
  exact div_mul_cancel₀ _ (by positivity)

theorem volume_ratio (m : Measure E) [m.IsAddHaarMeasure] (S : E →ₗ[ℝ] E)
    (hr : 0 < r) (hL : 0 < L)
    (hd : exp (-c)*(3*L)^Module.finrank ℝ E ≤ |LinearMap.det S|) :
    ENNReal.ofReal (exp (-c)) * m (ball (0:E) (3*r)) ≤ m (S '' ball (0:E) (r/L)) := by
  rw [m.addHaar_image_linearMap, m.addHaar_ball_of_pos _ (show 0 < 3*r by positivity),
    m.addHaar_ball_of_pos _ (div_pos hr hL),← mul_assoc,← mul_assoc]
  apply mul_le_mul_left
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = exp (-c)*(3*L)^Module.finrank ℝ E * (r/L)^Module.finrank ℝ E := by
      rw [mul_assoc,← mul_pow,show (3*L)*(r/L) = 3*r by field_simp]
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)

theorem wide_linear_images {μ : Measure E} {C : E → ℝ} (hr : 0 < r) (hU : Measurable U)
    (h : ∀ᵐ x ∂μ, ∃ (S : E →ₗ[ℝ] E) (L : ℝ), 0 < L ∧
      exp (-C x)*(3*L)^Module.finrank ℝ E ≤ |LinearMap.det S| ∧
      ∀ z, ‖z‖ < r/L → ‖S z‖ < r ∧ dist (U (S z + T x)) x < r) :
    Wide μ T C r := by
  letI : ProperSpace E := FiniteDimensional.proper_real E
  let m : Measure E := Measure.addHaar
  let V := m (ball (0:E) (3*r))
  have hv : V ≠ 0 := (Metric.measure_ball_pos m _ (by positivity : 0 < 3*r)).ne'
  have hf : V ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨V⁻¹ • m,inferInstance,U,hU,?_,?_⟩
  · intro y
    rw [Measure.smul_apply,smul_eq_mul,m.addHaar_ball_center]
    exact ENNReal.inv_mul_le_one _
  filter_upwards [h] with x hx
  obtain ⟨S,L,hL,hd,hz⟩ := hx
  rw [Measure.smul_apply,smul_eq_mul,mul_comm V⁻¹,← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hv) (Or.inl hf)).mpr
  apply le_trans (volume_ratio m S hr hL hd)
  rw [← measure_preimage_add_right m (T x) (ball (T x) r ∩ U ⁻¹' ball x r)]
  apply measure_mono
  rintro _ ⟨z,hz',rfl⟩
  rw [mem_ball,dist_zero_right] at hz'
  obtain ⟨h₁,h₂⟩ := hz z hz'
  exact ⟨by simpa only [mem_ball,dist_add_self_left] using h₁,h₂⟩

end HaarBall

section Shape

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {T U : E → E} {r c L : ℝ}

/-- The map S sends a ball into the range. The decoder on that
ellipsoid has speed at most L in the same parametrization. -/
theorem shaped {μ : Measure E} (hr : 0 < r) (hU : Measurable U)
    (S : E →ₗ[ℝ] E) (hL : 0 < L)
    (hd : exp (-c)*(3*L)^Module.finrank ℝ E ≤ |LinearMap.det S|)
    (h₁ : ∀ z, ‖S z‖ ≤ L*‖z‖)
    (h₂ : ∀ x z, dist (U (S z + T x)) x ≤ L*‖z‖) :
    Wide μ T (fun _ => c) r := by
  apply wide_linear_images hr hU
  apply ae_of_all
  intro x
  refine ⟨S,L,hL,hd,?_⟩
  intro z hz
  have he : L * ‖z‖ < r := by rw [mul_comm]; exact (lt_div_iff₀ hL).mp hz
  exact ⟨(h₁ z).trans_lt he,(h₂ x z).trans_lt he⟩

/-- The one-sided bound for maps contracting on average. A single
expanding block is allowed, at the expense of d times its log stretch. -/
theorem affine_volume {μ : Measure E} (hr : 0 < r) (hU : Measurable U)
    (hu : Function.LeftInverse U T) (S : E →ₗ[ℝ] E)
    (hS : ∀ x, T x = T 0 + S x) (hd : LinearMap.det S ≠ 0)
    (hL : 1 ≤ L) (hb : ∀ z, ‖S z‖ ≤ L*‖z‖) :
    Wide μ T (fun _ => (Module.finrank ℝ E:ℝ) * log (3*L) - log |LinearMap.det S|) r := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  refine shaped hr hU S hp (factor _ hp _ (abs_pos.mpr hd) _).le hb ?_
  intro x z
  have e : S z + T x = T (z+x) := by
    rw [hS x,hS (z+x),map_add]
    abel
  rw [e,hu _,dist_add_self_left]
  exact le_mul_of_one_le_left (norm_nonneg _) hL

end Shape

end LocalTest.Masked.Thickness
end
