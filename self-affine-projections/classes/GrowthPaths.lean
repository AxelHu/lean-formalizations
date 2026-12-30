import GrowthCost

noncomputable section
namespace FlagRecovery.Density
open Finset

namespace Growth
open Real

variable {x : ℕ → ℝ} {a : ℝ} {m k n L : ℕ}

theorem later (h : ∀ i ≤ k, 0 < x (n+i)) (hm : m ≤ k) :
    log (x (n+m)) - log (x n) - m*a ≤ surplus x a n k := by
  induction m generalizing n k with
  | zero => simpa using surplus_nonneg x a n k
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hi : ∀ i ≤ k, 0 < x ((n+1)+i) := by
        intro i hi
        rw [show n + 1 + i = n + (i+1) by omega]
        exact h (i+1) (by omega)
      have hn : 0 < x n := by simpa using h 0 (by omega)
      have hs : 0 < x (n+1) := h 1 (by omega)
      have hp := ih hi (by omega)
      rw [surplus, log_div hs.ne' hn.ne', show n + m.succ = n+1+m by omega,
        Nat.cast_succ]
      exact le_max_of_le_right (by linarith)

theorem no_jump (h : ∀ i ≤ k, 0 < x (n+i)) (hm : m ≤ k)
    (hs : ¬ 0 < surplus x a n k) :
    x (n+m) ≤ exp (m*a) * x n := by
  have hn : 0 < x n := by simpa using h 0 (by omega)
  have hp := later (a:=a) h hm
  have hd := h m hm
  apply (log_le_log_iff hd (mul_pos (exp_pos _) hn)).mp
  rw [log_mul (exp_pos _).ne' hn.ne', log_exp]
  linarith

def payment (x : ℕ → ℝ) (a : ℝ) (L i : ℕ) : ℝ :=
  if 0 < surplus x a i (L-i) then rate a else 0

theorem charge (h : ∀ i ≤ L, 0 < x i) (ha : 0 < a) :
    ∑ i ∈ range L, payment x a L i ≤
      ∑ i ∈ range L, cost (x (i+1) / x i) := by
  let P (i : ℕ) := slope a * surplus x a i (L-i)
  have hv (i : ℕ) (hi : i ∈ range L) :
      payment x a L i ≤ cost (x (i+1) / x i) + (P (i+1) - P i) := by
    have hi' := mem_range.mp hi
    have hp := increment (k:=L-(i+1)) ha (h i (by omega)) (h (i+1) (by omega))
    unfold payment P
    rw [show L-i = L-(i+1)+1 by omega]
    linarith
  have hs := sum_le_sum hv
  rw [sum_add_distrib, sum_range_sub] at hs
  have hd : P L = 0 := by simp [P, surplus]
  have h₀ : 0 ≤ P 0 := mul_nonneg (slope_nonneg ha) (surplus_nonneg _ _ _ _)
  linarith

theorem telescope (h : ∀ i ≤ L, 0 < x i) :
    ∑ i ∈ range L, cost (x (i+1) / x i) =
    log (x L) - log (x 0) + ∑ i ∈ range L, (x i / x (i+1) - 1) := by
  have he (i : ℕ) (hi : i ∈ range L) :
      cost (x (i+1) / x i) =
      log (x (i+1)) - log (x i) + (x i / x (i+1) - 1) := by
    have hi' := mem_range.mp hi
    rw [cost, log_div (h (i+1) (by omega)).ne' (h i (by omega)).ne', one_div, inv_div]
    ring
  rw [sum_congr rfl he, sum_add_distrib, sum_range_sub (fun i => log (x i))]

end Growth
end FlagRecovery.Density
