import TSAngle
import TSRadial

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace ThinSums.Cubic

/-- An explicit compact subset of the parameter plane. -/
def region (a : ℝ) : Set (ℝ × ℝ) := {z |
  z.1 ^ 2 + z.2 ^ 2 ≤ 1 ∧ normSq a z.1 z.2 ≤ 1}

theorem compact_region (a : ℝ) : IsCompact (region a) := by
  have hc : IsClosed (region a) := by
    have h1 : Continuous (fun p : ℝ × ℝ => p.1^2 + p.2^2) := by fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ => normSq a p.1 p.2) := by
      unfold normSq poly
      fun_prop
    exact (isClosed_le h1 (continuous_const (y := (1:ℝ)))).inter
      (isClosed_le h2 (continuous_const (y := (1:ℝ))))
  apply (isCompact_Icc (a := ((-1,-1) : ℝ × ℝ)) (b := (1,1))).of_isClosed_subset hc
  intro z hz
  have h : z.1 ^ 2 + z.2 ^ 2 ≤ 1 := hz.1
  change ((-1 : ℝ) ≤ z.1 ∧ (-1 : ℝ) ≤ z.2) ∧ z.1 ≤ 1 ∧ z.2 ≤ 1
  constructor <;> constructor <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

theorem radial_subset (a t d : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1/1000)
    (hd : d ∈ Ioc 0 (√(radius a (sin (4*t)) / 2))) :
    polarCoord.symm (d,t) ∈ region a := by
  have hs := abs_sin_le_one (4*t)
  have h0 := radius_range a _ ha hb hs
  have ht : 2*d^2 ≤ radius a (sin (4*t)) := by
    have hh := pow_le_pow_left₀ hd.1.le hd.2 2
    rw [sq_sqrt (by linarith [h0.1])] at hh
    linarith
  rw [polarCoord_symm_apply]
  change (d * cos t)^2 + (d * sin t)^2 ≤ 1 ∧ normSq a (d*cos t) (d*sin t) ≤ 1
  constructor
  · linarith [h0.2, polar_norm d t]
  · exact (inside a _ _ _ _ ha hb hs (polar_norm d t) (polar_angle d t) ht).trans
      (sub_le_self _ (by positivity))

theorem parameter_area (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1/1000) :
    ENNReal.ofReal (π/2 * (1 + a^2/4)) ≤ volume (region a) := by
  let r (t : ℝ) := radius a (sin (4*t)) / 2
  have hr (t : ℝ) : 0 ≤ r t :=
    div_nonneg (radius_range a _ ha hb (abs_sin_le_one _)).1.le (by norm_num)
  have h := radial_area (compact_region a).measurableSet r
    (by unfold r radius; fun_prop) hr (fun t d => radial_subset a t d ha hb)
  have he (t : ℝ) : r t / 2 = radius a (sin (4*t)) / 4 := by unfold r; ring
  simp_rw [he, radius_integral] at h
  exact h

theorem strict_area (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/1000) :
    ENNReal.ofReal (π / 2) < volume (region a) := by
  apply lt_of_lt_of_le _ (parameter_area a ha.le hb)
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  have h : 0 < (π/2)*(a^2/4) := by positivity
  linarith

/-- The same compact parameter set gives a strict area gain and all its
    outputs have norm at most one, while every linear pair has area at
    least two. The last assertion is expressed with the Gram determinant. -/
theorem witness (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/1000) :
    ∃ B : Set (ℝ × ℝ), IsCompact B ∧
      ENNReal.ofReal (π / 2) < volume B ∧
      (∀ z ∈ B, normSq a z.1 z.2 ≤ 1) ∧
      ∀ s t : ℝ, 4 ≤ (2 + s^2)*(2 + t^2) - (s+t)^2 := by
  exact ⟨region a, compact_region a, strict_area a ha hb, fun _ hz => hz.2, linear_minimum⟩

end ThinSums.Cubic
