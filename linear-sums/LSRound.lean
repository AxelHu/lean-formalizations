import LSOccupancy
import LSCrossing

/-! Rounding then translating each real digit into [0,1). -/
open Finset
open scoped Pointwise
noncomputable section
namespace LinearSums

def rnd (T x : ℝ) : ℝ := (⌊T*x⌋:ℝ) / T + 1/2

def digits (T : ℝ) (X : Finset ℝ) : Finset ℝ := X.image (rnd T)

theorem digits_card {T : ℝ} (hT : 0 < T) (X : Finset ℝ) :
    #(digits T X) = count T X := by
  have h : digits T X = (grid T X).image (fun i : ℤ => (i:ℝ)/T + 1/2) := by
    simp only [digits, grid, image_image]
    rfl
  rw [h]
  apply card_image_of_injOn
  intro i _ j _ heq
  have hh : (i:ℝ)/T = (j:ℝ)/T := add_right_cancel heq
  exact_mod_cast (div_left_inj' hT.ne').mp hh

theorem rnd_error {T : ℝ} (hT : 0 < T) (x : ℝ) :
    |T*rnd T x - T*(x+1/2)| ≤ 1 := by
  unfold rnd
  rw [mul_add, mul_div_cancel₀ _ hT.ne', mul_add, add_sub_add_right_eq_sub]
  exact abs_sub_le_iff.mpr
    ⟨by linarith [Int.floor_le (T*x)],by linarith [Int.lt_floor_add_one (T*x)]⟩

theorem digit_range {b : ℕ} (hb : 2 ≤ b) {X : Finset ℝ}
    (hX : ∀ x ∈ X, |x| ≤ 1/4) {z : ℝ} (hz : z ∈ digits (2^b) X) :
    (0 ≤ z ∧ z < 1) ∧ ∃ i : ℤ, (2:ℝ)^b*z = i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have hT : (0:ℝ) < 2^b := by positivity
  have hh : (4:ℝ) ≤ 2^b :=
    le_trans (by norm_num : (4:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) hb)
  obtain ⟨hl,hu⟩ := abs_le.mp (hX x hx)
  have hlow := mul_le_mul_of_nonneg_left hl hT.le
  have hup := mul_le_mul_of_nonneg_left hu hT.le
  have hr := Int.floor_le ((2:ℝ)^b*x)
  have hs := Int.lt_floor_add_one ((2:ℝ)^b*x)
  have key : 2^b * rnd (2^b) x = (⌊(2:ℝ)^b*x⌋:ℝ) + 2^b/2 := by
    unfold rnd
    rw [mul_add, mul_div_cancel₀ _ hT.ne']
    ring
  constructor
  · exact ⟨(mul_le_mul_iff_right₀ hT).mp (by rw [key]; linarith),
      (mul_lt_mul_iff_right₀ hT).mp (by rw [key]; linarith)⟩
  · refine ⟨⌊(2:ℝ)^b*x⌋ + 2^(b-1),?_⟩
    rw [key]
    push_cast
    congr 1
    rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0), ← pow_succ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]

def totalSize (ws : List ℝ) : ℝ := (ws.map abs).sum

theorem lin_near {T : ℝ} (hT : 0 < T) (X : Finset ℝ) (ws : List ℝ) :
    ∀ z ∈ lin (digits T X) ws, ∃ y ∈ lin X ws,
      |T*z - T*(y+ws.sum/2)| ≤ totalSize ws := by
  induction ws with
  | nil =>
    intro z hz
    have he : z = 0 := mem_singleton.mp hz
    exact ⟨0,by change (0:ℝ) ∈ ({0}:Finset ℝ); simp, by simp [he,totalSize]⟩
  | cons w ws ih =>
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,he⟩ := ih b hb
    refine ⟨w*t+y,mem_add.mpr ⟨w*t,mem_image_of_mem _ ht,y,hy,rfl⟩,?_⟩
    rw [List.sum_cons,
      show T*(w*rnd T t + b) - T*(w*t + y + (w+ws.sum)/2) =
          w*(T*rnd T t - T*(t+1/2)) + (T*b-T*(y+ws.sum/2)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (rnd_error hT t)) he

theorem count_approx {T C : ℝ} {X Y : Finset ℝ}
    (h : ∀ x ∈ X, ∃ y ∈ Y, |T*x-T*y| ≤ C) :
    count T X ≤ count T Y * dilCost C := by
  have inc : grid T X ⊆ grid T Y + Icc (-(width C : ℤ)) (width C : ℤ) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,hxy⟩ := h x hx
    have hw : |T*x-T*y| ≤ ((width C:ℤ):ℝ) := by
      push_cast
      linarith [width_bound C, le_abs_self C]
    have hp := near_grid hw
    rw [abs_sub_comm] at hw
    have hn := near_grid hw
    exact mem_add.mpr ⟨⌊T*y⌋,mem_image_of_mem _ hy,⌊T*x⌋ - ⌊T*y⌋,
      mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  exact (card_le_card inc).trans card_add_le

theorem rounded_bound {T : ℝ} (hT : 0 < T) (X : Finset ℝ) (ws : List ℝ) :
    count T (lin (digits T X) ws) ≤ 2 * count T (lin X ws) * dilCost (totalSize ws) := by
  have h : ∀ z ∈ lin (digits T X) ws, ∃ y ∈ lin X ws + {ws.sum/2},
      |T*z-T*y| ≤ totalSize ws := by
    intro z hz
    obtain ⟨y,hy,he⟩ := lin_near hT X ws z hz
    exact ⟨_, mem_add.mpr ⟨y,hy,ws.sum/2,mem_singleton_self _,rfl⟩, he⟩
  apply (count_approx h).trans
  apply Nat.mul_le_mul_right
  simpa using shift_cover T (lin X ws) {ws.sum/2}

end LinearSums
