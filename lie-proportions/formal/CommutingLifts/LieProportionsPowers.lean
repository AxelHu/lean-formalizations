module
public import CommutingLifts.LieProportionsRenewal

/-!
# Repeated words at a fixed radius
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Radius

theorem geometric {x : ℝ} (hx : 0 ≤ x) (hy : x < 1) (N : ℕ) :
    ∑ j ∈ range N, x ^ j ≤ (1-x)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hx hy]
  exact (summable_geometric_of_lt_one hx hy).sum_le_tsum _ (fun j _ => pow_nonneg hx j)

theorem geometric_tail {x : ℝ} (hx : 0 ≤ x) (hy : x < 1) (N : ℕ) :
    ∑ j ∈ range N, x ^ (j+1) ≤ x / (1-x) := by
  simp only [pow_succ, ← sum_mul, div_eq_mul_inv]
  rw [mul_comm x]
  exact mul_le_mul_of_nonneg_right (geometric hx hy N) hx

/-- The one-letter terms removed before Lie elimination. -/
theorem single_bound (m N : ℕ) :
    size m * ∑ j ∈ range N, point m ^ (j+1) ≤ 3 := by
  have h := small m
  have hpos := positive m
  have hd := two_le m
  refine (mul_le_mul_of_nonneg_left
    (geometric_tail hpos.le (by linarith) N) (by linarith : 0 ≤ size m)).trans ?_
  rw [← mul_div_assoc, show size m * point m = R from
    mul_div_cancel₀ _ (by linarith : size m ≠ 0), div_le_iff₀ (by linarith)]
  unfold R
  linarith

theorem rejected_bound (m p N : ℕ) (hp : 2 ≤ p) :
    ∑ j ∈ range N, (∑ i ∈ range N, rejected m p i) ^ (j+1) ≤ 4 := by
  have h := rej_bound m p N hp
  have hnn := sum_nonneg (s := range N) (f := rejected m p) (fun i _ => rej_nn _ _ _)
  refine (geometric_tail hnn (by linarith) N).trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Sum of the evaluations of every ordered string of the specified length,
    with the multiplicity exponent k+2. -/
def allWords (m p N k l : ℕ) : ℝ :=
  ∑ w : Fin (l+1) → Fin N, (∏ i, letter m p (w i)) ^ (k+2)

theorem allWords_eq (m p N k l : ℕ) :
    allWords m p N k l = (∑ i ∈ range N, letter m p i ^ (k+2)) ^ (l+1) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => letter m p i ^ (k+2)), Fintype.sum_pow]
  simp only [allWords, prod_pow]

theorem multiplicity (m p N k : ℕ) (hp : 2 ≤ p) :
    ∑ i ∈ range N, letter m p i ^ (k+2) ≤ (19/20) ^ k * (193/200) := by
  obtain ⟨hs, hb⟩ := square_bound m p N hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ (19/20)^k))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (letter_nn _ _ _) (hb i hi) k) (sq_nonneg _)

theorem repeats (m p N k : ℕ) (hp : 2 ≤ p) :
    (∑ l ∈ range N, allWords m p N k l) ≤ (19/20) ^ k * (193/7) := by
  let x := ∑ i ∈ range N, letter m p i ^ (k+2)
  have hn : 0 ≤ x := sum_nonneg fun i _ => pow_nonneg (letter_nn m p i) _
  have hu : x ≤ (19/20)^k * (193/200) := multiplicity m p N k hp
  have hb : x ≤ 193/200 := hu.trans
    (mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
  simp only [allWords_eq]
  refine (geometric_tail hn (by linarith) N).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ (19/20)^k)]

def envelope (m p N : ℕ) : ℝ :=
  size m * (∑ j ∈ range N, point m ^ (j+1)) +
  (∑ j ∈ range N, (∑ i ∈ range N, rejected m p i) ^ (j+1)) +
  ∑ k ∈ range N, ∑ l ∈ range N, allWords m p N k l

theorem uniform (m p N : ℕ) (hp : 2 ≤ p) : envelope m p N ≤ 560 := by
  have h := sum_le_sum (s := range N) fun k _ => repeats m p N k hp
  rw [← sum_mul] at h
  have hgeom := geometric (by norm_num : (0:ℝ) ≤ 19/20) (by norm_num) N
  unfold envelope
  linarith [single_bound m N, rejected_bound m p N hp]

end Radius

end LieProportions

end
end CommutingLifts
