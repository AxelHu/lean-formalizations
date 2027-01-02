import WHEnvelope

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Selection
namespace Allowance

variable {A : ℕ → Weight} {r : ℕ → ℕ} {t c : ℕ → ℝ}

theorem roof_avg (h : Allowance A r t c) (hA : Nested A)
    {k : ℕ} (ht : 0 < t k) (n : ℕ) :
    avg h.roof.F (t k) n ≤ (A (r k)).K (scale (r k) * t k) + 1 := by
  let l := r k
  let w := A l
  let b := scale l
  let g (i : ℕ) := (A i).reduced (scale i) (c i)
  obtain ⟨m, hm⟩ := exists_nat_gt ((2:ℝ)^n*t k)
  let I := Finset.Ico (l+1) m
  have hmain : avg h.roof.F (t k) n ≤ avg w.omegaFn (b*t k) n +
      ∑ i ∈ I, avg (g i) (t k) n := by
    unfold avg
    rw [sum_comm (s := I), ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have hjn := (mem_range.mp hj).le
    have h1 : 0 < (2:ℝ)^j * t k := by positivity
    have h2 : (2:ℝ)^j * t k ≤ scale m := by
      apply le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hjn) ht.le)
      unfold scale
      linarith
    have hup := h.roof_le hA l m h1 h2
    rw [← sum_mul, ← add_mul, mul_left_comm _ b]
    exact mul_le_mul_of_nonneg_right hup (by positivity)
  apply hmain.trans
  apply add_le_add (w.avg_le_K (mul_pos (scale_pos _) ht) n)
  apply le_trans _ (budget_sum I)
  exact sum_le_sum fun i hi => h.charge i k (Finset.mem_Ico.mp hi).1 n

end Allowance
end Selection

end MixedWhitney
