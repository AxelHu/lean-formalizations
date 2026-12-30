import FirstDifference
import Sampling
import Mathlib.Tactic.GCongr

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Series


variable {R : Type*} [NormedField R]
  {N n m : ℕ} {q r d B₀ : ℝ} {B a : ℕ → R}

def small (a : ℕ → R) (q : ℝ) (n : ℕ) :=
  (∑ k ∈ range n, ‖deficit a k‖ / q^(k+1)) ≤ 1/2

theorem contract (hp : 0 < q) (hd : 0 ≤ B₀)
    (h : small a q (n+1)) (hf : ‖force a B n‖ ≤ B₀ * q^(n+1))
    (ih : ∀ j ≤ n, ‖change B j‖ ≤ 2 * B₀ * q^j) :
    ‖change B (n+1)‖ ≤ 2 * B₀ * q^(n+1) := by
  have each (k : ℕ) (hk : k ∈ range (n+1)) :
      ‖deficit a k * change B (n-k)‖ ≤
        ‖deficit a k‖ / q^(k+1) * (2 * B₀ * q^(n+1)) := by
    rw [norm_mul]
    rw [mem_range] at hk
    refine (mul_le_mul_of_nonneg_left (ih _ (by omega)) (norm_nonneg _)).trans_eq ?_
    rw [show q^(n+1) = q^(k+1) * q^(n-k) by rw [← pow_add, show k+1+(n-k)=n+1 by omega]]
    field_simp
  rw [difference a B]
  refine (norm_add_le _ _).trans (le_trans (add_le_add hf
    ((norm_sum_le _ _).trans (sum_le_sum each))) ?_)
  rw [← sum_mul]
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ 2 * B₀ * q^(n+1))) _) ?_
  linarith

theorem change_bound (hp : 0 < q) (hd : 0 ≤ B₀)
    (h0 : ‖B 0‖ ≤ 2*B₀) (h : ∀ j < N, small a q (j+1))
    (hf : ∀ j < N, ‖force a B j‖ ≤ B₀ * q^(j+1)) :
    ∀ n ≤ N, ‖change B n‖ ≤ 2*B₀ * q^n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => simpa [change] using h0
    | succ j =>
      exact contract hp hd (h j hn) (hf j hn)
        (fun i hi => ih i (by omega) (by omega))

theorem compare (hp : 0 < q) (hq : q ≤ 1) (hd : 0 ≤ B₀)
    (hc : ∀ j ≤ N, ‖change B j‖ ≤ 2*B₀*q^j) (hm : m ≤ n+1) (hn : n ≤ N) :
    ‖B n - B N‖ ≤ N * (2*B₀*q^m) := by
  rw [norm_sub_rev, ← sum_Ico_sub B hn]
  refine (norm_sum_le _ _).trans ?_
  have each (i : ℕ) (hi : i ∈ Ico n N) :
      ‖B (i+1) - B i‖ ≤ 2*B₀*q^m := by
    rw [mem_Ico] at hi
    exact (hc (i+1) (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hq (by omega))
        (by positivity))
  refine (sum_le_sum each).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

end Series

end FlagRecovery.Pressure
