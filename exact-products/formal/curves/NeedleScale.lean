import NeedleSlope

noncomputable section
namespace FlagRecovery.Curve.Grid
open Set Real Filter


/-! Express both coordinates in units of the fine mesh.
There are Q=n·4^n targets, on a grid of denominator 16Q. -/

abbrev Pixel := ℤ × ℤ

def rows (n : ℕ) := n*2^n
def targets (n : ℕ) := rows n * 2^n

def units (n : ℕ) : ℝ := 16 * (targets n:ℝ)
def slope (n i : ℕ) := (i:ℝ)/targets n
def rowParam (n j : ℕ) := (j:ℝ)/2^n

def X (n i : ℕ) : ℤ := 16*targets n + 8*i

def raw (n i : ℕ) : ℝ := (X n i:ℝ)^2/units n + 16*2^n*drift n (slope n i)
def Y (n i : ℕ) : ℤ := ⌊raw n i⌋
def goal (n i : ℕ) : Pixel := (X n i,Y n i)

def centre (n j i : ℕ) := (X n i - 16*(j:ℝ))/units n
def ordinate (n j i : ℕ) : ℤ := ⌊(Y n i:ℝ) - units n * centre n j i ^ 2 + 1/2⌋
def source (n j i : ℕ) : Pixel := (16*j,ordinate n j i)

theorem units_eq (n : ℕ) : units n = 16*n*(2:ℝ)^n*2^n := by
  unfold units targets rows
  push_cast
  ring

theorem X_eq (n i : ℕ) : (X n i:ℝ) = units n + 8*i := by
  unfold X units
  push_cast
  rfl

theorem X_pos (n i : ℕ) : units n ≤ (X n i:ℝ) := by
  rw [X_eq]
  simp

theorem size_pos {n : ℕ} (h : 3 ≤ n) : 0 < targets n := by
  have : 0 < n := by omega
  unfold targets rows
  positivity

theorem power_small {n : ℕ} (h : 3 ≤ n) : 8 ≤ (2:ℝ)^n :=
  (show (8:ℝ) ≤ 2^3 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)

theorem units_pos {n : ℕ} (h : 3 ≤ n) : 0 < units n := by
  have t := size_pos h
  unfold units
  positivity

theorem units_large {n : ℕ} (h : 3 ≤ n) : 16 ≤ units n := by
  have e : (1:ℝ) ≤ targets n := by exact_mod_cast size_pos h
  unfold units
  linarith

theorem slope_ok {n i : ℕ} (hi : i < targets n) :
    0 ≤ slope n i ∧ slope n i < 1 := by
  unfold slope
  have : 0 < targets n := by omega
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast hi)⟩

theorem row_small {n j : ℕ} (h : 3 ≤ n) (r : j < rows n) :
    16*(j:ℝ) ≤ units n/8 := by
  have a := mul_le_mul_of_nonneg_left (power_small h) (by positivity : 0 ≤ (rows n:ℝ))
  have l : (j:ℝ) < rows n := by exact_mod_cast r
  unfold units targets
  push_cast
  linarith

theorem centre_ok {n j i : ℕ} (h : 3 ≤ n) (r : j < rows n) (hi : i < targets n) :
    7/8 ≤ centre n j i ∧ centre n j i ≤ 3/2 := by
  have e : (i:ℝ) < targets n := by exact_mod_cast hi
  rw [centre,le_div_iff₀ (units_pos h),div_le_iff₀ (units_pos h),X_eq]
  constructor
  · linarith [row_small h r,show (0:ℝ) ≤ i by positivity]
  · unfold units
    linarith [show (0:ℝ) ≤ j by positivity]

theorem centre_step {n i l : ℕ} (h : 3 ≤ n) (j : ℕ) (il : i < l) :
    centre n j i + 8/units n ≤ centre n j l := by
  have e : (i:ℝ)+1 ≤ l := by exact_mod_cast il
  rw [centre,centre,X_eq,X_eq,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (units_pos h).le

theorem round_gap (n j i : ℕ) :
    -(1/2:ℝ) ≤ (ordinate n j i:ℝ) + units n * centre n j i ^ 2 - Y n i ∧
    (ordinate n j i:ℝ) + units n * centre n j i ^ 2 - Y n i ≤ 1/2 := by
  unfold ordinate
  generalize he : (Y n i:ℝ) - units n * centre n j i ^ 2 + 1/2 = w
  constructor <;> linarith [Int.floor_le w,Int.lt_floor_add_one w]

theorem raw_gap (n j i : ℕ) :
    |(ordinate n j i:ℝ) - (raw n i - units n*centre n j i ^ 2) + 1/2| ≤ 1 := by
  obtain ⟨a,b⟩ := round_gap n j i
  unfold Y at a b
  exact abs_le.mpr (by constructor <;>
    linarith [Int.floor_le (raw n i),Int.lt_floor_add_one (raw n i)])

theorem dist_formula {n : ℕ} (h : 3 ≤ n) (j i : ℕ) :
    raw n i - units n*centre n j i ^ 2 =
    32*j-(16*j:ℝ)^2/units n + 16*2^n*
      (rowParam n j*slope n i+drift n (slope n i)) := by
  have u : 0 < (targets n:ℝ) := by exact_mod_cast size_pos h
  unfold raw centre rowParam slope
  rw [X_eq]
  unfold units
  field_simp
  ring

end FlagRecovery.Curve.Grid
