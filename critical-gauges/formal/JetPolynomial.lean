import JetDegree
import JetAnalytic
import JetNormalize
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Uniform normalization for honest multivariate polynomials, indexed
by the standard total degree. The reading is evaluated at all three
coordinates, with arbitrary real coefficients. -/

noncomputable section
open Set Metric Real Filter Topology MvPolynomial
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Fibre

abbrev Polynomial3 := MvPolynomial (Fin 3) ℝ
def value (p : Polynomial3) (x : Point) := MvPolynomial.eval x p

variable {N : ℕ} {p : Polynomial3}

theorem coordinate_power {f : Point → ℝ} (h : Degree N f) (i : Fin 3) (k : ℕ) :
    Degree (N+k) (fun x => f x * (x i)^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simp only [pow_succ,← mul_assoc]
    exact ih.coordinate i

theorem monomial_degree (m : Fin 3 →₀ ℕ) (a : ℝ) :
    Degree (m.sum fun _ e => e) (value (monomial m a)) := by
  induction m using Finsupp.induction₂ with
  | zero =>
    have eq : value (monomial 0 a) = fun _ => a := by ext x; simp [value]
    rw [eq]
    exact degree_const _ _
  | add_single i d m _ _ ih =>
    rw [Finsupp.sum_add_index (by simp) (by simp),Finsupp.sum_single_index (by simp),
      monomial_add_single]
    have e : value (monomial m a * X i ^ d) = fun x => value (monomial m a) x * x i ^ d := by
      ext x
      simp [value]
    rw [e]
    exact coordinate_power ih i d

theorem degree_sum {ι : Type*} (s : Finset ι) (r : ι → Polynomial3)
    (h : ∀ i ∈ s, Degree N (value (r i))) :
    Degree N (value (∑ i ∈ s, r i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have eq : value 0 = fun _ => 0 := by ext x; simp [value]
    rw [eq]
    exact degree_const _ _
  | @insert i s ne ih =>
    rw [Finset.sum_insert ne]
    have e : value (r i + ∑ j ∈ s, r j) = value (r i) + value (∑ j ∈ s, r j) := by
      ext x
      simp [value]
    rw [e]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j m => h _ (Finset.mem_insert_of_mem m))

theorem bounded_degree (d : p.totalDegree ≤ N) : Degree N (value p) := by
  rw [p.as_sum]
  exact degree_sum _ _ (fun m h => (monomial_degree m _).mono ((le_totalDegree h).trans d))

theorem polynomial_controlled (d : p.totalDegree ≤ N) (nc : ∃ x y, value p x ≠ value p y) :
    Controlled N 0 (value p) := by
  have h := bounded_degree d
  have ana : AnalyticOnNhd ℝ (value p) univ := AnalyticOnNhd.eval_mvPolynomial p
  intro w
  let f := value p ∘ word w
  have smooth : ContDiff ℝ ∞ f := h.smooth.comp (smooth_word w)
  have high (x : Point) : iteratedFDeriv ℝ (N+1) f x = 0 := by
    unfold f
    rw [jet_word h.smooth,h.high]
    ext
    rfl
  have pos : 0 < weight f N := by
    obtain ⟨x,y,e⟩ := nc
    obtain ⟨n,pn,nz⟩ := analytic_nonflat ana isPreconnected_univ
      ⟨x,mem_univ _,y,mem_univ _,e⟩ (mem_univ (word w 0))
    have dn : n ≤ N := by
      by_contra! lt
      cases n with
      | zero => omega
      | succ n => exact nz ((h.mono (show N ≤ n by omega)).high _)
    have u := lower_word h.smooth w n 0
    have a : 0 < inverseCost := zero_lt_one.trans_le cost_large
    exact (pos_of_mul_pos_left ((norm_pos_iff.mpr nz).trans_le u) (by positivity)).trans_le
      (single_le _ pn dn)
  apply normalize smooth pos
  intro x _
  rw [high,norm_zero,zero_mul]

end Critical.Cantor.Jets
end
