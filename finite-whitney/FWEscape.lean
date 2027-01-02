import FWPeak
import Mathlib.Analysis.Calculus.Deriv.Comp
import FWBernstein
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Polynomial Set
open Polynomial.Chebyshev

theorem escape_interval {n : ℕ} (hn : 0 < n) {P : ℝ[X]} (hP : P.natDegree ≤ n)
    {s : ℝ} (hs : 0 < s) (hm : 4*n ≤ s * |P.derivative.eval 0|) :
    ∃ e : ℝ, |e| = 1 ∧ ∃ u ∈ Icc (0:ℝ) s, 3 ≤ |P.eval (e*u)| := by
  let Q := C (1/3:ℝ) * P.comp (C s * X)
  have hQ : Q.natDegree ≤ n := by
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_comp]
    exact (Nat.mul_le_mul hP ((natDegree_C_mul_le _ _).trans natDegree_X.le)).trans
      (Nat.mul_one n).le
  by_contra! h
  have heach (t : ℝ) (ht : |t| ≤ 1) : |P.eval (s*t)| < 3 := by
    have he : |s*t| ≤ s := by
      rw [abs_mul,abs_of_pos hs]
      exact mul_le_of_le_one_right hs.le ht
    rcases le_total 0 (s*t) with hsg | hsg
    · simpa only [one_mul] using h 1 abs_one (s*t) ⟨hsg,(le_abs_self _).trans he⟩
    · simpa using h (-1) (by norm_num) (-(s*t))
        ⟨neg_nonneg.mpr hsg,(neg_le_abs _).trans he⟩
  have hsmall (t : ℝ) (ht : |t| ≤ 1) : |Q.eval t| ≤ 1 := by
    simp only [Q, eval_mul,eval_C,eval_comp,eval_X,abs_mul]
    rw [abs_of_pos (show (0:ℝ) < 1/3 by norm_num)]
    linarith [heach t ht]
  have hb := bernstein_center hn hQ hsmall
  have he : Q.derivative.eval 0 = 1/3 * (s * P.derivative.eval 0) := by
    simp only [Q,derivative_C_mul,derivative_comp,derivative_X,
      eval_mul,eval_C,eval_comp,eval_X,mul_zero,mul_one]
  rw [he,abs_mul,abs_mul,abs_of_pos hs, abs_of_pos (show (0:ℝ) < 1/3 by norm_num)] at hb
  linarith [show (0:ℝ) < n by exact_mod_cast hn]

variable {Y : Type*} [TopologicalSpace Y] {A : Set Y}

/-- Each member of the family is the restriction of the input polynomial
to a parametric line. Translating along that line uses the same number t
for every member of the family. -/
theorem polynomial_peak (hc : IsCompact A) {n : ℕ} (hn : 0 < n) (P : Y → ℝ[X])
    (hp : ∀ y ∈ A, (P y).natDegree ≤ n)
    (hf : Continuous (fun q : Y × ℝ => (P q.1).eval q.2))
    (h₀ : ∀ y ∈ A, |(P y).eval 0| ≤ 1) {a : Y} (ha : a ∈ A)
    (hm : 0 < |(P a).derivative.eval 0|) :
    ∃ x ∈ A, ∃ t : ℝ, 1 < |(P x).eval t| ∧
      (∀ y ∈ A, |(P y).eval t| ≤ |(P x).eval t|) ∧
      |(P a).derivative.eval 0| * |(P x).eval t| ≤ 8*n * |(P x).derivative.eval t| := by
  let M := |(P a).derivative.eval 0|
  let s : ℝ := 4*n / M
  have hs : 0 < s := by unfold s M; positivity
  have he : s*M = 4*n := div_mul_cancel₀ _ hm.ne'
  obtain ⟨e,he',u,hu,heu⟩ := escape_interval hn (hp a ha) hs he.ge
  let f : Y → ℝ → ℝ := fun y r => (P y).eval (e*r)
  let v : Y → ℝ → ℝ := fun y r => (P y).derivative.eval (e*r) * e
  have hh (y : Y) (_ : y ∈ A) (r : ℝ) (_ : r ∈ Icc (0:ℝ) s) :
      HasDerivAt (f y) (v y r) r := by
    have h₁ : HasDerivAt (fun t : ℝ => e*t) e r := by
      simpa only [mul_one] using (hasDerivAt_id' r).const_mul e
    exact ((P y).hasDerivAt (e*r)).comp r h₁
  obtain ⟨x,hx,t,_,hbig,hmax,hder⟩ :=
    peak_shift hc hs f v (hf.comp (continuous_fst.prodMk
      ((continuous_const (y := e)).mul continuous_snd))) hh
        (by simpa [f] using h₀) ⟨a,ha,u,hu,heu⟩
  refine ⟨x,hx,e*t,hbig,hmax,?_⟩
  simp only [v,abs_mul,he',mul_one] at hder
  apply (mul_le_mul_of_nonneg_left hder hm.le).trans
  change M * _ ≤ _
  rw [← mul_assoc,← mul_assoc,mul_comm M 2,mul_assoc 2,mul_comm M s,he]
  exact le_of_eq (by ring)

end FiniteWhitney
