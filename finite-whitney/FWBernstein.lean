import FWReflection
import Mathlib.Algebra.Polynomial.Eval.Degree

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Polynomial Real Lagrange
open Polynomial.Chebyshev

lemma derivative_sum {n : ℕ} (hn : Odd n) {P : ℝ[X]} (hP : P.natDegree ≤ n) :
    P.derivative.eval 0 = -(nodal (range (n+1)) (extrema n)).eval 0 *
      ∑ i ∈ range (n+1), (P.eval (extrema n i) /
       ∏ j ∈ (range (n+1)).erase i, (extrema n i - extrema n j)) / (extrema n i)^2 := by
  have hdeg : P.degree < ↑(range (n+1)).card := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hP)
  conv => lhs; rw [eq_interpolate (extrema_anti hn.pos).injOn hdeg,
    interpolate_eq_sum,map_sum,eval_finset_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [derivative_C_mul,eval_mul,eval_C]
  rw [← nodal,nodal_tail_derivative hn hi]
  ring

/-- Bernstein's estimate at the origin with an odd degree bound. -/
theorem bernstein_odd {n : ℕ} (hn : Odd n) {P : ℝ[X]} (hP : P.natDegree ≤ n)
    (hy : ∀ x : ℝ, |x| ≤ 1 → |P.eval x| ≤ 1) :
    |P.derivative.eval 0| ≤ (n:ℝ) := by
  apply le_trans _ (chebyshev_at_zero n)
  rw [derivative_sum hn hP, derivative_sum (P := T ℝ n) hn (by simp [natDegree_T])]
  rw [abs_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (le_abs_self _)
  apply sum_le_sum
  intro i hi
  rw [T_node hn.pos i,denominator_ratio (extrema_anti hn.pos) hi,
    abs_div,abs_div,abs_of_nonneg (sq_nonneg (extrema n i))]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (hy _ (Real.abs_cos_le_one _)) (abs_nonneg _))
    (sq_nonneg _)

/-- Remove the even terms if the supplied degree bound is even. -/
theorem bernstein_center {n : ℕ} (hn : 0 < n) {P : ℝ[X]} (hP : P.natDegree ≤ n)
    (hy : ∀ x : ℝ, |x| ≤ 1 → |P.eval x| ≤ 1) :
    |P.derivative.eval 0| ≤ (n:ℝ) := by
  rcases Nat.even_or_odd n with h | h
  case inr => exact bernstein_odd h hP hy
  let Q := C (1/2:ℝ) * (P - P.comp (C (-1) * X))
  have hodd : Odd (n-1) := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j-1,by omega⟩
  have hQ : Q.natDegree ≤ n-1 := by
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_sub,comp_C_mul_X_coeff]
    by_cases he : n = i
    · rw [← he,h.neg_one_pow,mul_one,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (p := P) (by omega),zero_mul,sub_self]
  have hsmall (x : ℝ) (hx : |x| ≤ 1) : |Q.eval x| ≤ 1 := by
    have hx' := hy (-x) (by rwa [abs_neg])
    simp only [Q,eval_mul,eval_sub,eval_comp,eval_C,eval_X,neg_one_mul,abs_mul]
    rw [abs_of_pos (show 0 < (1/2:ℝ) by norm_num)]
    linarith [hy x hx,abs_sub (P.eval x) (P.eval (-x))]
  have he : Q.derivative.eval 0 = P.derivative.eval 0 := by
    simp only [Q,derivative_C_mul,map_sub,derivative_comp,derivative_X,
      eval_mul,eval_C,eval_sub,eval_one,eval_comp,eval_X,mul_zero]
    ring
  rw [← he]
  exact (bernstein_odd hodd hQ hsmall).trans (by exact_mod_cast Nat.sub_le n 1)

end FiniteWhitney
