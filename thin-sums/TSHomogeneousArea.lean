import TSHarmonics
import TSRadial

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace ThinSums.Homogeneous

lemma harmonic_integral (c : ℝ) (hc : c ≠ 0) :
    ∫ t in (-π)..π, cos (c*t) = c⁻¹ * (2*sin (c*π)) := by
  rw [intervalIntegral.integral_comp_mul_left cos hc, integral_cos, mul_neg, sin_neg, smul_eq_mul]
  ring

theorem radial_integral (a : ℝ) :
    (∫ t in (-π)..π, radial a t / 2) = π * (1 + 3*a^2/50) := by
  have hh {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-π) π :=
    hf.intervalIntegrable _ _
  simp only [harmonic_expansion, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (hh (by fun_prop)) (hh (by fun_prop)),
    intervalIntegral.integral_add (hh (by fun_prop)) (hh (by fun_prop)),
    intervalIntegral.integral_add (hh (by fun_prop)) (hh (by fun_prop)),
    intervalIntegral.integral_add (hh (by fun_prop)) (hh (by fun_prop)),
    intervalIntegral.integral_const, smul_eq_mul]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [harmonic_integral 2 (by norm_num), harmonic_integral 4 (by norm_num),
      harmonic_integral 6 (by norm_num), harmonic_integral 8 (by norm_num)]
  have hs (i : ℕ) : sin (i * π) = 0 := sin_nat_mul_pi i
  have h2 : sin (2*π) = 0 := sin_two_pi
  have h4 : sin (4*π) = 0 := by simpa using hs 4
  have h6 : sin (6*π) = 0 := by simpa using hs 6
  have h8 : sin (8*π) = 0 := by simpa using hs 8
  rw [h2, h4, h6, h8]
  ring

def region (a : ℝ) : Set (ℝ × ℝ) := {z |
  z.1 ^ 2 + z.2 ^ 2 ≤ 2 ∧ normSq a z.1 z.2 ≤ 1}

theorem compact_region (a : ℝ) : IsCompact (region a) := by
  have hc : IsClosed (region a) := by
    have h1 : Continuous (fun p : ℝ × ℝ => p.1^2 + p.2^2) := by fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ => normSq a p.1 p.2) := by
      unfold normSq first second
      fun_prop
    exact (isClosed_le h1 (continuous_const (y := (2:ℝ)))).inter
      (isClosed_le h2 (continuous_const (y := (1:ℝ))))
  apply (isCompact_Icc (a := ((-2,-2) : ℝ × ℝ)) (b := (2,2))).of_isClosed_subset hc
  intro z hz
  have h : z.1 ^ 2 + z.2 ^ 2 ≤ 2 := hz.1
  change ((-2 : ℝ) ≤ z.1 ∧ (-2 : ℝ) ≤ z.2) ∧ z.1 ≤ 2 ∧ z.2 ≤ 2
  constructor <;> constructor <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

theorem radial_subset (a t d : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1/1000000)
    (hd : d ∈ Ioc 0 (√(radial a t))) :
    polarCoord.symm (d,t) ∈ region a := by
  have h0 := radial_bounds ha hb t
  have ht := pow_le_pow_left₀ hd.1.le hd.2 2
  rw [sq_sqrt h0.1.le] at ht
  rw [polarCoord_symm_apply]
  change (d * cos t)^2 + (d * sin t)^2 ≤ 2 ∧ normSq a (d*cos t) (d*sin t) ≤ 1
  constructor
  · rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
    exact ht.trans h0.2
  · rw [norm_profile _ _ _ _ (cos_sq_add_sin_sq t)]
    exact inside ha hb (inner_bound t) (square_bounds t).1 (square_bounds t).2
      (sq_nonneg d) ht

/-- The area gain is strict for every sufficiently small positive parameter. -/
theorem parameter_area (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1/1000000) :
    ENNReal.ofReal (π * (1 + 3*a^2/50)) ≤ volume (region a) := by
  rw [← radial_integral a]
  exact radial_area (compact_region a).measurableSet (radial a)
    (by unfold radial boundary innerTerm squareTerm first second; fun_prop)
    (fun t => (radial_bounds ha hb t).1.le) (fun t d => radial_subset a t d ha hb)

end ThinSums.Homogeneous
