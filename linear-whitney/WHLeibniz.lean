import WHCost
import WHTerms

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Weight
variable (w : Weight)

/-- Group a Leibniz sum by the order falling on the first factor.
    The entries f and g can be the respective maxima at each order. -/
theorem leibniz {s x y B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hB : 0 ≤ B)
    {f g : ℕ → ℝ} (j : ℕ)
    (hf : ∀ i ≤ j, |f i| ≤ x^i * w.D s i)
    (hg : ∀ i ≤ j, |g i| ≤ B * y^i * w.D s i) :
    |∑ i ∈ range (j+1), f i * g (j-i) * j.choose i| ≤
      B * (x+y)^j * w.D s j := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [add_pow, mul_sum, sum_mul]
  apply sum_le_sum
  intro i hi
  have hij := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [abs_mul, Nat.abs_cast]
  have hi0 := w.D_pos s i
  have hd := w.D_mul s i (j-i)
  rw [Nat.add_sub_of_le hij] at hd
  calc
    _ ≤ x^i * w.D s i * (B * y^(j-i) * w.D s (j-i)) * j.choose i := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hf i hij)
        (hg _ (Nat.sub_le _ _)) (abs_nonneg _) (by positivity)) (Nat.cast_nonneg _)
    _ = B * (x^i * y^(j-i) * j.choose i) * (w.D s i * w.D s (j-i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

/-- Exponential loss in the cutoff is offset by the Taylor bound
    in *every* derivative order. -/
theorem cancellation {s x y B e : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hB : 0 ≤ B) (he : 0 ≤ e) {f g : ℕ → ℝ} (j : ℕ)
    (hf : ∀ i ≤ j, |f i| ≤ x^i * w.D s i)
    (hg : ∀ i ≤ j, |g i| ≤ B * e^(w.order s) * w.Z s * y^i * w.D s i) :
    |∑ i ∈ range (j+1), f i * g (j-i) * j.choose i| ≤
      B * (Real.exp 1 * e)^(w.order s) * (x+y)^j * w.M j := by
  have hz := w.Z_pos hs
  apply (w.leibniz hx hy (by positivity : 0 ≤ B * e^(w.order s) * w.Z s)
    j hf hg).trans
  calc
    _ = B * e^(w.order s) * (x+y)^j * (w.D s j * w.Z s) := by ring
    _ ≤ B * e^(w.order s) * (x+y)^j * (Real.exp (w.order s) * w.M j) :=
      mul_le_mul_of_nonneg_left (w.cost hs j) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_one]
      ring

theorem error_limit {e : ℝ} (he : 0 ≤ e) (hsmall : Real.exp 1 * e < 1)
    (B z : ℝ) (j : ℕ) :
    Tendsto (fun s => B * (Real.exp 1 * e)^(w.order s) * z^j * w.M j)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hsmall).comp
    w.order_limit
  simpa only [mul_zero, zero_mul, Function.comp_def] using
    (((ht.const_mul B).mul_const (z^j)).mul_const (w.M j))

end Weight

end MixedWhitney
