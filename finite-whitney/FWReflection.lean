import FWChebyshev

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Polynomial Real Lagrange
open Polynomial.Chebyshev

lemma extrema_flip {n i : ℕ} (hn : 0 < n) (hi : i ∈ range (n+1)) :
    extrema n (n-i) = -extrema n i := by
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  unfold extrema
  rw [Nat.cast_sub h,← Real.cos_pi_sub]
  congr 1
  field_simp

lemma odd_extrema_ne {n i : ℕ} (hn : Odd n) (hi : i ∈ range (n+1)) :
    extrema n i ≠ 0 := by
  have hn' := hn.pos
  intro he
  have h := extrema_flip hn' hi
  rw [he,neg_zero] at h
  have hv := (extrema_anti hn').injOn
  have heq := hv (show n-i ∈ (range (n+1) : Finset ℕ) by simp only [mem_range]; omega) hi
    (h.trans he.symm)
  obtain ⟨k,hk⟩ := hn
  have := mem_range.mp hi
  omega

lemma nodal_split_at_zero {v : ℕ → ℝ} {s : Finset ℕ} {i : ℕ}
    (hi : i ∈ s) (h : v i ≠ 0) :
    (nodal (s.erase i) v).eval 0 = (nodal s v).eval 0 / (-v i) := by
  rw [eq_div_iff (neg_ne_zero.mpr h),nodal_eq_mul_nodal_erase hi]
  simp [mul_comm]

lemma nodal_deriv_zero {n : ℕ} (hn : Odd n) :
    (nodal (range (n+1)) (extrema n)).derivative.eval 0 = 0 := by
  let w := fun i => (nodal ((range (n+1)).erase i) (extrema n)).eval 0
  have hw (i) (hi : i ∈ range (n+1)) : w (n+1-1-i) = -w i := by
    have hj : n-i ∈ range (n+1) := by simp only [mem_range]; omega
    unfold w
    rw [Nat.add_sub_cancel,nodal_split_at_zero hj (odd_extrema_ne hn hj),
      nodal_split_at_zero hi (odd_extrema_ne hn hi),extrema_flip hn.pos hi]
    simp [div_neg]
  have hs : ∑ i ∈ range (n+1), w i = -∑ i ∈ range (n+1), w i := by
    calc
      _ = ∑ i ∈ range (n+1), w (n+1-1-i) := (sum_range_reflect w (n+1)).symm
      _ = ∑ i ∈ range (n+1), -w i := sum_congr rfl hw
      _ = _ := sum_neg_distrib w
  rw [derivative_nodal,eval_finset_sum]
  change ∑ i ∈ range (n+1), w i = 0
  linarith

lemma nodal_tail_derivative {n i : ℕ} (hn : Odd n) (hi : i ∈ range (n+1)) :
    (nodal ((range (n+1)).erase i) (extrema n)).derivative.eval 0 =
      -(nodal (range (n+1)) (extrema n)).eval 0 / (extrema n i)^2 := by
  have he := nodal_deriv_zero hn
  rw [nodal_eq_mul_nodal_erase hi, derivative_mul] at he
  simp only [map_sub,derivative_X,derivative_C,sub_zero,one_mul,eval_add,eval_mul,
    eval_sub,eval_X,eval_C,zero_sub] at he
  rw [nodal_eq_mul_nodal_erase hi,eval_mul,eval_sub,eval_X,eval_C,zero_sub]
  rw [eq_div_iff (pow_ne_zero 2 (odd_extrema_ne hn hi))]
  linear_combination -(extrema n i) * he

lemma chebyshev_at_zero (n : ℕ) :
    |(T ℝ n).derivative.eval 0| ≤ (n:ℝ) := by
  have ht := U_real_cos (Real.pi/2) ((n:ℤ)-1)
  rw [Real.cos_pi_div_two,Real.sin_pi_div_two,mul_one] at ht
  rw [T_derivative_eq_U,eval_mul,eval_intCast,Int.cast_natCast,ht,abs_mul,abs_of_nonneg
    (Nat.cast_nonneg _)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.abs_sin_le_one _)

end FiniteWhitney
