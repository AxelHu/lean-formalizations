import NeedleScale
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

noncomputable section
namespace FlagRecovery.Curve.Grid
open Set Real Filter


/-! Both coordinates of the target squares are separated.
Rounding is performed before choosing the input ordinates. -/
def grid (n : ℕ) := (Finset.range (targets n)).image (goal n)
def Separated (T : Finset Pixel) :=
  ∀ p ∈ T, ∀ q ∈ T, p ≠ q → 8 ≤ |p.1-q.1| ∧ 8 ≤ |p.2-q.2|

theorem raw_between {n i j : ℕ} (h : 3 ≤ n) (a : i < j) :
    14 ≤ raw n j - raw n i := by
  have inc : (1:ℝ) ≤ (j:ℝ) - i := by
    have e : (i:ℝ)+1 ≤ j := by exact_mod_cast a
    linarith
  have s : slope n i ≤ slope n j :=
    div_le_div_of_nonneg_right (by exact_mod_cast a.le) (by positivity)
  have v : 16*((j:ℝ)-i) ≤ (X n j:ℝ)^2/units n - (X n i:ℝ)^2/units n := by
    rw [← sub_div,le_div_iff₀ (units_pos h),X_eq,X_eq]
    linarith only [mul_nonneg (sub_nonneg.mpr
      (show (i:ℝ) ≤ j by exact_mod_cast a.le))
      (show 0 ≤ (j:ℝ)+i by positivity)]
  have id : (16:ℝ)*2^n*(n*(slope n i - slope n j)) = -(16/2^n)*((j:ℝ)-i) := by
    have p : 0 < n := by omega
    unfold slope targets rows
    push_cast
    field_simp
    ring
  have t := mul_le_mul_of_nonneg_left (drift_mono s n) (by positivity : 0 ≤ (16:ℝ)*2^n)
  rw [id] at t
  have q : 16/(2:ℝ)^n ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith [power_small h])
  have r := mul_le_mul_of_nonneg_right q (show 0 ≤ (j:ℝ)-i by linarith)
  unfold raw
  linarith

theorem goal_gap {n i j : ℕ} (h : 3 ≤ n) (a : i < j) :
    X n i + 8 ≤ X n j ∧ Y n i + 11 ≤ Y n j := by
  constructor
  · unfold X
    omega
  · have e : (Y n i:ℝ) + 11 ≤ (Y n j:ℝ) := by
      unfold Y
      linarith [Int.floor_le (raw n i),Int.lt_floor_add_one (raw n j), raw_between h a]
    exact_mod_cast e

theorem separated {n : ℕ} (h : 3 ≤ n) : Separated (grid n) := by
  intro p hp q hq ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
  change 8 ≤ |X n i - X n j| ∧ 8 ≤ |Y n i - Y n j|
  rcases lt_trichotomy i j with l | e | r
  · obtain ⟨a,b⟩ := goal_gap h l
    constructor <;> refine le_trans ?_ (neg_le_abs _) <;> omega
  · exact False.elim (ne (congrArg (goal n) e))
  · obtain ⟨a,b⟩ := goal_gap h r
    constructor <;> refine le_trans ?_ (le_abs_self _) <;> omega

theorem grid_card (n : ℕ) : (grid n).card = targets n := by
  unfold grid
  rw [Finset.card_image_of_injective,Finset.card_range]
  intro i j eq
  have e : X n i = X n j := congrArg Prod.fst eq
  unfold X at e
  omega

end FlagRecovery.Curve.Grid
