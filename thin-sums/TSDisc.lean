import TSCubic

noncomputable section
namespace ThinSums.Cubic

def profile (a s c r : ℝ) :=
  r + a * (r ^ 2 * s) + a ^ 2 / 2 * (1 + (r - 1) * c)

lemma radius_range (a s : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1 / 1000) (hs : |s| ≤ 1) :
    0 < radius a s ∧ radius a s ≤ 2 := by
  have hr := abs_le.mp (radius_error a s ha hb hs)
  constructor <;> linarith [hr.1, hr.2]

lemma profile_mono (a s c x y : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1 / 1000)
    (hs : |s| ≤ 1) (hc : |c| ≤ 50) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    profile a s c x ≤ profile a s c y := by
  have h1 : -(4 * a) ≤ a * (y + x) * s := by
    have hsum : y + x ≤ 4 := by linarith
    have hpos : 0 ≤ y + x := by linarith
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hs).1
      (mul_nonneg ha hpos), mul_le_mul_of_nonneg_left hsum ha]
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hc).1 (sq_nonneg a)
  have hz : 0 ≤ 1 + a*(y+x)*s + a^2/2*c := by nlinarith
  rw [← sub_nonneg]
  convert mul_nonneg (sub_nonneg.mpr hxy) hz using 1
  unfold profile
  ring

lemma profile_edge (a s c : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1 / 1000)
    (hs : |s| ≤ 1) (hc : |c| ≤ 50) :
    profile a s c (radius a s) ≤ 1 - a ^ 2 / 8 := by
  let z := radius a s - 1
  have hz : |z| ≤ 2 * a := radius_error a s ha hb hs
  have hu : |2*s^2 - 3/4| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [(abs_le.mp hs).1, (abs_le.mp hs).2]
  have h1 : 2*a^3*s*(2*s^2-3/4) ≤ 4*a^3 := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 2*a^3 by positivity)]
    calc
      _ ≤ 2*a^3*1*2 := by gcongr
      _ = _ := by ring
  have h2 : a*s*z^2 ≤ 4*a^3 := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_pow]
    calc
      _ ≤ a*1*(2*a)^2 := by gcongr
      _ = _ := by ring
  have h3 : a^2/2*z*c ≤ 50*a^3 := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ a^2/2 by positivity)]
    calc
      _ ≤ a^2/2*(2*a)*50 := by gcongr
      _ = _ := by ring
  have heq : profile a s c (radius a s) =
      1 - a^2/4 + 2*a^3*s*(2*s^2-3/4) + a*s*z^2 + a^2/2*z*c := by
    unfold profile z radius
    ring
  rw [heq]
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg a), sq_nonneg a]

/-- Every point of this explicit perturbed disc maps into the unit ball. -/
theorem inside (a s x y r : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1 / 1000) (hs : |s| ≤ 1)
    (hr : r = 2*(x^2+y^2)) (hangle : r^2*s = 16*x*y*(x^2-y^2))
    (hrho : r ≤ radius a s) : normSq a x y ≤ 1 - a^2/8 := by
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hm := (radius_range a s ha hb hs).2
  have hc := correction_bound x y r hr (hrho.trans hm)
  rw [norm_identity a x y s r hr hangle]
  exact (profile_mono a s _ r _ ha hb hs hc hr0 hrho hm).trans (profile_edge _ _ _ ha hb hs hc)

end ThinSums.Cubic
