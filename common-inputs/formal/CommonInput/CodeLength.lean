import FlatIncidence.FiniteReading
import Mathlib.Order.Interval.Finset.Nat

/-! Coding from a marginal weight on a finite label alphabet. -/

noncomputable section

namespace CommonInput

namespace Cover

open Finset FlatIncidence.Bin

variable {Ω L : Type*} [Fintype Ω] [DecidableEq L]

/-- A non-normalized finite Kraft bound in natural logarithms.
The coding alphabet may contain unused labels. -/
theorem label_bound (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (hn : ∑ x, w x = 1)
    (p : Ω → L) (s : Finset L) (hp : ∀ x, p x ∈ s) (q : L → ℝ)
    (hq : ∀ a ∈ s, 0 ≤ q a) (hpq : ∀ x, 0 < q (p x)) {r : ℝ}
    (hr : 0 < r) (cost : ∑ a ∈ s, q a ≤ r) :
    label w p ≤ entropy w (fun x => q (p x)) + Real.log r := by
  let g (x : Ω) := q (p x) / mass w p (p x)
  have pos (x : Ω) : 0 < g x := div_pos (hpq x) (sampled_pos w hw p x)
  have bound : ∑ x, w x * g x ≤ r := by
    rw [← sum_fiberwise_of_maps_to (fun x (_ : x ∈ univ) => hp x)]
    apply le_trans _ cost
    apply sum_le_sum
    intro a ha
    have eq : ∑ x ∈ univ with p x = a, w x * g x =
        mass w p a * (q a / mass w p a) := by
      calc
        _ = ∑ x ∈ univ with p x = a, w x * (q a / mass w p a) := by
          apply sum_congr rfl
          intro x hx
          unfold g
          rw [(mem_filter.mp hx).2]
        _ = _ := by rw [← sum_mul, as_sum, sum_filter]
    rw [eq]
    by_cases h : mass w p a = 0
    · rw [h, zero_mul]
      exact hq a ha
    · exact (mul_div_cancel₀ _ h).le
  have h := tangent w g (fun x => (hw x).le) hn pos hr bound
  have e : entropy w g = entropy w (fun x => q (p x)) - label w p := by
    unfold label entropy
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    unfold g
    rw [Real.log_div (hpq x).ne' (sampled_pos w hw p x).ne']
    ring
  rw [e] at h
  linarith

def harmonic (r : ℕ) : ℝ := ∑ i ∈ Icc 1 r, (i : ℝ)⁻¹

theorem harmonic_pos {r : ℕ} (hr : 1 ≤ r) : 0 < harmonic r := by
  refine sum_pos ?_ ⟨1, mem_Icc.mpr ⟨le_rfl,hr⟩⟩
  intro i hi
  have h : 0 < i := (mem_Icc.mp hi).1
  positivity

theorem harmonic_log (r : ℕ) (hr : 1 ≤ r) : harmonic r ≤ 1 + Real.log r := by
  induction r, hr using Nat.le_induction with
  | base => simp [harmonic]
  | succ n hn ih =>
    have nh : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    have np : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have st : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    have e : (n : ℝ) / (n+1 : ℕ) - 1 = -((n+1 : ℕ) : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      have h := mul_inv_cancel₀ np.ne'
      push_cast at h ⊢
      linarith
    have h := Real.log_le_sub_one_of_pos (div_pos nh np)
    rw [e, Real.log_div nh.ne' np.ne'] at h
    have inc : harmonic (n+1) = ((n+1 : ℕ) : ℝ)⁻¹ + harmonic n := by
      unfold harmonic
      rw [st, sum_insert (by simp)]
    rw [inc]
    linarith

theorem index_cost (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (hn : ∑ x, w x = 1)
    (p : Ω → ℕ) {r : ℕ} (hr : 1 ≤ r) (range_p : ∀ x, 1 ≤ p x ∧ p x ≤ r) :
    label w p ≤ (∑ x, w x * Real.log (p x)) + Real.log (harmonic r) := by
  have h := label_bound w hw hn p (Icc 1 r) (fun x => mem_Icc.mpr (range_p x))
    (fun i => (i : ℝ)⁻¹) (fun _ _ => by positivity)
    (fun x => by have : 0 < p x := (range_p x).1; positivity) (harmonic_pos hr) le_rfl
  simpa [entropy] using h

end Cover

end CommonInput
