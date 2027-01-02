import TSHomogeneous

noncomputable section
namespace ThinSums.Homogeneous

variable {a l m t : ℝ}

lemma coefficient_bounds (hl : |l| ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 4) :
    |8*l^2 - 2*m - 1/100| ≤ 17 := by
  have hb : l^2 ≤ 1 := by nlinarith [(abs_le.mp hl).1, (abs_le.mp hl).2]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg l]

lemma boundary_bound (ha : 0 ≤ a) (hb : a ≤ 1/1000000)
    (hl : |l| ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 4) :
    |boundary a l m - 1| ≤ 3*a := by
  have hv := coefficient_bounds hl hm hm'
  have heq : boundary a l m - 1 = -(2*a*l) + (8*l^2-2*m-1/100)*a^2 := by
    unfold boundary
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  rw [abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ 2*a by positivity),
      abs_mul, abs_of_nonneg (sq_nonneg a)]
  calc
    _ ≤ 2*a*1 + 17*a^2 := by gcongr
    _ ≤ _ := by nlinarith

lemma boundary_range (ha : 0 ≤ a) (hb : a ≤ 1/1000000)
    (hl : |l| ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 4) :
    0 < boundary a l m ∧ boundary a l m ≤ 2 := by
  have h := abs_le.mp (boundary_bound ha hb hl hm hm')
  constructor <;> linarith [h.1, h.2]

lemma profile_mono (ha : 0 ≤ a) (hb : a ≤ 1/1000000)
    (hl : |l| ≤ 1) (hm : 0 ≤ m)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    profile a l m x ≤ profile a l m y := by
  have hsum : 0 ≤ y + x := by linarith
  have hb' : y+x ≤ 4 := by linarith
  have hp : 0 ≤ 1 + 2*a*l*(y+x) := by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hl).1 (mul_nonneg ha hsum)
    have h2 := mul_le_mul_of_nonneg_left hb' ha
    linarith
  have he : x + 2*a*l*x^2 ≤ y + 2*a*l*y^2 := by
    rw [← sub_nonneg]
    convert mul_nonneg (sub_nonneg.mpr hxy) hp using 1
    ring
  unfold profile
  exact add_le_add he (by gcongr)

lemma edge (ha : 0 ≤ a) (hb : a ≤ 1/1000000)
    (hl : |l| ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 4) :
    profile a l m (boundary a l m) ≤ 1 := by
  let z := boundary a l m - 1
  have hz : |z| ≤ 3*a := boundary_bound ha hb hl hm hm'
  have hv := coefficient_bounds hl hm hm'
  have h1 : 4*a^3*l*(8*l^2-2*m-1/100) ≤ 68*a^3 := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 4*a^3 by positivity)]
    calc
      _ ≤ 4*a^3*1*17 := by gcongr
      _ = _ := by ring
  have h2 : 2*a*l*z^2 ≤ 18*a^3 := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 2*a by positivity), abs_pow]
    calc
      _ ≤ 2*a*1*(3*a)^2 := by gcongr
      _ = _ := by ring
  have h3 : 2*a^2*m*(boundary a l m ^ 3-1) ≤ 168*a^3 := by
    have hρ := boundary_range ha hb hl hm hm'
    have hf : boundary a l m ^ 2 + boundary a l m + 1 ≤ 7 := by
      nlinarith [hρ.1, hρ.2]
    have hp : 0 ≤ boundary a l m ^ 2 + boundary a l m + 1 := by
      linarith [sq_nonneg (boundary a l m), hρ.1]
    have he : boundary a l m ^ 3-1 =
        z * (boundary a l m ^ 2 + boundary a l m + 1) := by unfold z; ring
    rw [he]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*a^2*m by positivity), abs_mul, abs_of_nonneg hp]
    calc
      _ ≤ 2*a^2*4*(3*a*7) := by gcongr
      _ = _ := by ring
  have ht : profile a l m (boundary a l m) =
      1 - a^2/100 + 4*a^3*l*(8*l^2-2*m-1/100) + 2*a*l*z^2 +
        2*a^2*m*(boundary a l m ^ 3-1) := by
    unfold profile z boundary
    ring
  rw [ht]
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg a), sq_nonneg a]

theorem inside (ha : 0 ≤ a) (hb : a ≤ 1/1000000)
    (hl : |l| ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 4)
    (ht : 0 ≤ t) (ht' : t ≤ boundary a l m) :
    profile a l m t ≤ 1 :=
  (profile_mono ha hb hl hm ht ht' (boundary_range ha hb hl hm hm').2).trans
    (edge ha hb hl hm hm')

end ThinSums.Homogeneous
