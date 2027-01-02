import WHWeight

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

/-- Cost of translating a k-th order bound by distance r. -/
def mon (r : ℝ) (k : ℕ) : ℝ := r^k / k.factorial

lemma mon_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ mon r k := by
  unfold mon
  positivity

theorem translate (r t : ℝ) (k : ℕ) :
    ∑ i ∈ range (k+1), mon r i * mon t (k-i) = mon (r+t) k := by
  unfold mon
  rw [add_pow, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hik := Nat.le_of_lt_succ (mem_range.mp hi)
  have hcast : (k.choose i:ℝ) * i.factorial * (k-i).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  field_simp
  rw [← hcast]
  ring

theorem shift_control {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    {i k : ℕ} (hi : i ≤ k) : mon r i * mon t (k-i) ≤ mon (r+t) k := by
  rw [← translate]
  exact single_le_sum
    (f := fun a => mon r a * mon t (k-a))
    (fun _ _ => mul_nonneg (mon_nonneg hr _) (mon_nonneg ht _))
    (mem_range.mpr (Nat.lt_succ_of_le hi))

lemma exp_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : Real.exp (1/2) ≤ 2 := by
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    norm_num
  rw [show (1:ℝ) = 1/2 + 1/2 by norm_num, Real.exp_add]
  exact (mul_le_mul hhalf hhalf (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

lemma eta_small : 77 * Real.exp 1 / 2^14 < 1/32 ∧
    Real.exp 1 * (77 * Real.exp 1 / 2^14) < 1 := by
  have h : 77 * Real.exp 1 / 2^14 < 1/32 := by linarith [exp_le_four]
  exact ⟨h, (mul_le_mul exp_le_four h.le (by positivity) (by norm_num)).trans_lt
    (by norm_num)⟩

lemma geom_cost {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1/2) (n : ℕ) :
    ∑ i ∈ range n, x^i ≤ 2 := by
  have h := hasSum_geometric_of_lt_one hx (by linarith)
  apply (h.summable.sum_le_tsum (range n) (fun i _ => pow_nonneg hx i)).trans
  change (∑' i, (fun j => x^j) i) ≤ 2
  rw [h.tsum_eq, ← one_div]
  exact (div_le_iff₀ (by linarith : 0 < 1 - x)).mpr (by linarith)

/-- A bound for a finite tail, with no dependence on the upper degree. -/
lemma geom_block {x B : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1/2) (hB : 0 ≤ B)
    (n m : ℕ) {f : ℕ → ℝ} (hf : ∀ k ∈ Finset.Ico n m, f k ≤ B * x^k) :
    ∑ k ∈ Finset.Ico n m, f k ≤ 2 * B * x^n := by
  apply (sum_le_sum hf).trans
  rw [sum_Ico_eq_sum_range]
  simp only [pow_add, ← mul_assoc]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (geom_cost hx hb (m-n))
    (by positivity : 0 ≤ B * x^n)).trans_eq (by ring)

end MixedWhitney
