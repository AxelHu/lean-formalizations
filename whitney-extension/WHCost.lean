import WHClip

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Weight
variable (w : Weight)

/-- The estimate with a uniform cutoff, ending at or before the chosen order. -/
lemma prefix_cost {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : j ≤ w.order s) :
    ((w.order s : ℝ) / s)^j * w.Z s ≤ w.M j := by
  rcases (w.order s).eq_zero_or_pos with hn|hn
  · simpa [show j = 0 by omega] using w.Z_le_one s
  calc
    _ ≤ ((w.order s : ℝ) / s)^j * (w.M j * (s / (w.order s : ℝ))^j) :=
      mul_le_mul_of_nonneg_left (w.Z_le hj) (by positivity)
    _ = _ := by rw [div_pow, div_pow]; field_simp

/-- The factorial gained after index n, without any regularity across scales. -/
lemma suffix_product {s : ℝ} (hs : 0 < s) (a : ℕ) :
    (a.factorial : ℝ) * w.M (w.order s) ≤ s^a * w.M (w.order s + a) := by
  let n := w.order s
  induction a with
  | zero => simp
  | succ a ih =>
    have hu := w.positive (n+a)
    have hbound : (a:ℝ)+1 ≤ s * w.u (n+a) :=
      (div_le_iff₀ hu).mp ((w.R_count n a).trans (w.order_lt hs).le)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc,
      ← Nat.add_assoc (w.order s) a 1, M_succ, pow_succ]
    have hm := w.M_pos (w.order s)
    apply (mul_le_mul hbound ih (by positivity) (mul_pos hs hu).le).trans_eq
    unfold n
    ring

lemma fixed_cost {s : ℝ} (hs : 0 < s) (j : ℕ) :
    ((w.order s : ℝ) / s)^j * w.Z s ≤ Real.exp (w.order s) * w.M j := by
  let n := w.order s
  rcases le_total j n with hj|hj
  · exact (w.prefix_cost hs hj).trans (le_mul_of_one_le_left (w.M_pos j).le
      (Real.one_le_exp (by positivity)))
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hmf : 0 < (a.factorial:ℝ) := by positivity
  have hz := w.prefix_cost hs (le_refl n)
  change ((n : ℝ) / s)^(n+a) * w.Z s ≤ Real.exp (n:ℝ) * w.M (n+a)
  calc
    _ = ((n:ℝ)/s)^a * (((n:ℝ)/s)^n * w.Z s) := by rw [pow_add]; ring
    _ ≤ ((n:ℝ)/s)^a * w.M n := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = (n:ℝ)^a / a.factorial * ((a.factorial:ℝ) * w.M n) / s^a := by rw [div_pow]; field_simp
    _ ≤ Real.exp (n:ℝ) * (s^a * w.M (n+a)) / s^a := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (Real.pow_div_factorial_le_exp n (by positivity) a)
        (w.suffix_product hs a) (mul_pos hmf (w.M_pos _)).le (Real.exp_pos _).le
    _ = _ := by field_simp

/-- (2.5). Either the last quotient is unchanged or every quotient up to
    this point has been replaced by n / s. -/
theorem cost {s : ℝ} (hs : 0 < s) (j : ℕ) :
    w.D s j * w.Z s ≤ Real.exp (w.order s) * w.M j := by
  induction j with
  | zero => simpa [D] using w.fixed_cost hs 0
  | succ j ih =>
    rcases le_total ((w.order s:ℝ) / s) (w.u j) with hm|hm
    · rw [D_succ, M_succ, d, max_eq_left hm, mul_right_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih (w.positive _).le
    have he : w.D s (j+1) = ((w.order s:ℝ)/s)^(j+1) := by
      unfold D
      calc
        _ = ∏ _i ∈ range (j+1), (w.order s:ℝ)/s := by
          refine prod_congr rfl fun i hi => max_eq_right ?_
          exact (w.mono (Nat.le_of_lt_succ (mem_range.mp hi))).trans hm
        _ = _ := by rw [prod_const, card_range]
    rw [he]
    exact w.fixed_cost hs _

end Weight

end MixedWhitney
