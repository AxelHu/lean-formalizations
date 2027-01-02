import FWLagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Polynomial Real
open Polynomial.Chebyshev

def extrema (n i : ℕ) : ℝ := Real.cos ((i:ℝ) * Real.pi / n)

theorem T_bounded (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |(T ℝ n).eval x| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  rw [← Real.cos_arccos h₁ h₂,T_real_cos]
  exact Real.abs_cos_le_one _

lemma T_node {n : ℕ} (hn : 0 < n) (i : ℕ) :
    (T ℝ n).eval (extrema n i) = (-1)^i := by
  unfold extrema
  rw [T_real_cos,Int.cast_natCast,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
    Real.cos_nat_mul_pi]

lemma extrema_anti {n : ℕ} (hn : 0 < n) :
    StrictAntiOn (extrema n) (range (n+1)) := by
  have hx (i : ℕ) (hi : i ∈ range (n+1)) :
      (i:ℝ) * Real.pi / n ∈ Set.Icc (0:ℝ) Real.pi := by
    have hi' : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    refine ⟨by positivity,(div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr ?_⟩
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hi' Real.pi_pos.le
  intro i hi j hj hij
  apply Real.strictAntiOn_cos (hx i hi) (hx j hj)
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos) (by positivity)

lemma sign_denominator {n i : ℕ} {v : ℕ → ℝ}
    (hv : StrictAntiOn v (range (n+1))) (hi : i ∈ range (n+1)) :
    ∏ j ∈ (range (n+1)).erase i, (v i - v j) =
      (-1:ℝ)^i * ∏ j ∈ (range (n+1)).erase i, |v i - v j| := by
  let s := (range (n+1)).erase i
  have he : s.filter (fun j => j < i) = range i := by
    ext j
    simp only [s,mem_filter,mem_erase,mem_range]
    have h := mem_range.mp hi
    omega
  have hs : ∏ j ∈ s, (if j < i then (-1:ℝ) else 1) = (-1:ℝ)^i := by
    rw [← prod_filter (fun j => j < i) (fun _ => (-1:ℝ)),he,prod_const,card_range]
  rw [← hs,← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h,abs_of_neg (sub_neg.mpr (hv hj' hi h))]
    ring
  · rw [if_neg h.not_gt,abs_of_pos (sub_pos.mpr (hv hi hj' h)),one_mul]

lemma denominator_ratio {n i : ℕ} {v : ℕ → ℝ}
    (hv : StrictAntiOn v (range (n+1))) (hi : i ∈ range (n+1)) :
    (-1:ℝ)^i / ∏ j ∈ (range (n+1)).erase i, (v i - v j) =
      1 / |∏ j ∈ (range (n+1)).erase i, (v i - v j)| := by
  rw [abs_prod,sign_denominator hv hi,one_div]
  exact (div_mul_cancel_left₀ (show (-1:ℝ)^i ≠ 0 by positivity) _)

theorem bound_endpoint {n : ℕ} (hn : 0 < n) {P : ℝ[X]} (hP : P.natDegree ≤ n)
    (hy : ∀ x : ℝ, |x| ≤ 1 → |P.eval x| ≤ 1) :
    |P.derivative.eval 1| ≤ (n:ℝ)^2 := by
  let s := range (n+1)
  let v := extrema n
  let den (i : ℕ) := ∏ j ∈ s.erase i, (v i - v j)
  let num (i : ℕ) := ∑ t ∈ (s.erase i).powersetCard (s.card - (1+1)),
                          ∏ j ∈ t, (1 - v j)
  have hv := extrema_anti hn
  have hform (Q : ℝ[X]) (hQ : Q.natDegree ≤ n) :
      Q.derivative.eval 1 = ∑ i ∈ s, Q.eval (v i) / den i * num i := by
    have hh : Q.degree < ↑s.card := by
      rw [show s.card = n+1 from card_range _]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hQ)
    have he := Lagrange.eval_iterate_derivative_eq_sum hv.injOn hh
      (show 1 < s.card by simp [s,hn]) 1
    simpa only [Function.iterate_one, Nat.factorial_one, Nat.cast_one, one_mul] using he
  have ht := hform (T ℝ n) (by simp [natDegree_T])
  rw [derivative_T_eval_one,Int.cast_natCast] at ht
  rw [hform P hP,ht]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have hp : 0 ≤ num i := sum_nonneg fun _ _ => prod_nonneg fun _ _ =>
    sub_nonneg.mpr (Real.cos_le_one _)
  have he : (T ℝ n).eval (v i) / den i = 1 / |den i| := by
    rw [T_node hn i]
    exact denominator_ratio hv hi
  rw [he,abs_mul,abs_of_nonneg hp,abs_div]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hy _ (Real.abs_cos_le_one _)) (abs_nonneg _)) hp

end FiniteWhitney
