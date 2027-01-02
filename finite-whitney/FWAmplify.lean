import FWEscape

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Polynomial
open Polynomial.Chebyshev

/-- All three operations have the same parameters across the family. -/
def amplified (l : ℕ) (t d : ℝ) (P : ℝ[X]) : ℝ[X] :=
  (T ℝ l).comp (C d * P.comp (X + C t))

theorem amplified_degree {n k l : ℕ} {P : ℝ[X]} (hp : P.natDegree ≤ n)
    (hk : l*n ≤ k) (t d : ℝ) : (amplified l t d P).natDegree ≤ k := by
  have hb : (P.comp (X + C t)).natDegree ≤ n := by
    rw [natDegree_comp]
    have he : (X + C t).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le natDegree_X.le (by simp))
    exact (Nat.mul_le_mul hp he).trans (Nat.mul_one n).le
  rw [amplified,natDegree_comp,natDegree_T, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans hb)).trans hk

theorem amplified_value {t d : ℝ} (l : ℕ) {P : ℝ[X]}
    (h : |d * P.eval t| ≤ 1) : |(amplified l t d P).eval 0| ≤ 1 := by
  rw [amplified,eval_comp,eval_mul,eval_comp,eval_C,eval_add,eval_X,eval_C,zero_add]
  exact T_bounded l h

theorem amplified_slope {t d : ℝ} (l : ℕ) {P : ℝ[X]}
    (h : d * P.eval t = 1) :
    |(amplified l t d P).derivative.eval 0| = |d| * |P.derivative.eval t| * (l:ℝ)^2 := by
  simp only [amplified,derivative_comp,derivative_C_mul,map_add,derivative_C,derivative_X,
    add_zero,one_mul,eval_mul,eval_C,eval_comp,eval_add,eval_X,zero_add,h,
    derivative_T_eval_one,Int.cast_natCast]
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (l:ℝ))]

lemma degree_budget {n k : ℕ} (hn : 0 < n) (hk : n ≤ k) :
    (k:ℝ) ≤ 2*(k/n : ℕ)*n := by
  have h1 := Nat.mod_lt k hn
  have h2 := Nat.div_mul_le_self k n
  have h3 := Nat.mod_add_div k n
  have h4 := Nat.le_mul_of_pos_right n (Nat.div_pos hk hn)
  have h5 : k ≤ 2*(k/n)*n := by rw [mul_assoc,mul_comm (k/n) n]; omega
  exact_mod_cast h5

/-- Translation, normalization, then Chebyshev composition. Supremizing
the resulting inequality gives the tail estimate for Markov factors. -/
theorem uniform_amplification {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    (hc : IsCompact A) {n k : ℕ} (hn : 0 < n) (hk : n ≤ k)
    (P : Y → ℝ[X]) (hp : ∀ y ∈ A, (P y).natDegree ≤ n)
    (hf : Continuous (fun q : Y × ℝ => (P q.1).eval q.2))
    (h₀ : ∀ y ∈ A, |(P y).eval 0| ≤ 1) {a : Y} (ha : a ∈ A)
    (hm : 0 < |(P a).derivative.eval 0|) :
    ∃ x ∈ A, ∃ t d : ℝ,
      (∀ y ∈ A, (amplified (k/n) t d (P y)).natDegree ≤ k ∧
         |(amplified (k/n) t d (P y)).eval 0| ≤ 1) ∧
      |(P a).derivative.eval 0| * (k:ℝ)^2 ≤
        32 * (n:ℝ)^3 * |(amplified (k/n) t d (P x)).derivative.eval 0| := by
  obtain ⟨x,hx,t,ht,hmax,hs⟩ := polynomial_peak hc hn P hp hf h₀ ha hm
  let d := ((P x).eval t)⁻¹
  have hp' : 0 < |(P x).eval t| := zero_lt_one.trans ht
  have he : d * (P x).eval t = 1 := inv_mul_cancel₀ (abs_pos.mp hp')
  have he' : |d| * |(P x).eval t| = 1 := by rw [← abs_mul,he,abs_one]
  refine ⟨x,hx,t,d,?_,?_⟩
  · intro y hy
    refine ⟨amplified_degree (hp y hy) (Nat.div_mul_le_self _ _) _ _,amplified_value _ ?_⟩
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hmax y hy) (abs_nonneg d)).trans he'.le
  · rw [amplified_slope _ he]
    have he'' : |(P a).derivative.eval 0| ≤ 8 * n * (|d| * |(P x).derivative.eval t|) := by
      calc
        _ = |d| * (|(P a).derivative.eval 0| * |(P x).eval t|) := by
          rw [mul_comm _ |(P x).eval t|,← mul_assoc,he',one_mul]
        _ ≤ _ := (mul_le_mul_of_nonneg_left hs (abs_nonneg d)).trans (le_of_eq (by ring))
    apply (mul_le_mul he'' (pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_budget hn hk) 2)
      (sq_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)

end FiniteWhitney
