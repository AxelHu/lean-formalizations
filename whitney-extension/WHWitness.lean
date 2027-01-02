import WHDual

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open Real
namespace Weight
variable (w : Weight)

def test (k : ℕ) : ℝ := min (w.u (k-1)) (w.level k)

lemma test_pos {k : ℕ} (hk : 0 < k) : 0 < w.test k :=
  lt_min (w.positive _) (w.level_pos hk)

lemma test_cap (k : ℕ) : w.capProduct (w.test k) k = w.L k := by
  rw [L_product]
  apply prod_congr rfl
  intro j hj
  have h := w.mono (show j ≤ k-1 by have := mem_range.mp hj; omega)
  rw [test, ← min_assoc, min_eq_left h]

theorem dual_witness {k : ℕ} (hk : 0 < k) :
    log (w.L k) ≤ k * log (w.test k) - w.K (w.test k) + 2*k := by
  let t := w.test k
  have ht := w.test_pos hk
  have h1 : t ≤ w.u (k-1) := min_le_left _ _
  have h2 : t*w.R (k-1) ≤ k :=
    (le_div_iff₀ (w.R_pos _)).mp (min_le_right _ _)
  obtain ⟨i,hi,he⟩ := lp_prefix w.positive w.mono ht (k-1)
  have hsm : (∑ j ∈ range (k-1), beta (t / w.u j)) ≤
      ((k-1:ℕ):ℝ) + (i * log t - log (w.M i)) := by
    calc
      _ ≤ ∑ j ∈ range (k-1), (1 + lp (t / w.u j)) :=
        sum_le_sum fun j _ => (lp_beta (div_pos ht (w.positive j))).2
      _ = _ := by
        unfold t
        rw [sum_add_distrib, he]
        simp [M]
  have hik : i ≤ k := by omega
  have hl := w.cap_compare ht hik
  rw [w.test_cap] at hl
  have hl' := log_le_log (w.L_pos k) hl
  rw [log_mul (w.M_pos _).ne' (pow_pos ht _).ne', log_pow, Nat.cast_sub hik] at hl'
  rw [w.K_tail ht h1]
  rw [Nat.cast_sub hk, Nat.cast_one] at hsm
  unfold t at *
  linarith only [hl',hsm,h2]

end Weight

end MixedWhitney
