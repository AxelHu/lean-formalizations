import TailProducts
import CrossingBounds
import SeriesStability

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {C R : Type*} [Fintype C] [NormedField R] [NormedAlgebra ℝ R]
  {d N m n j l k t u v : ℕ} {row : Fin d → Law C} {c : C} {L : Rates}
  {w : Stream C d → ℕ → ℕ → R} {I F : Stream C d → R}
  {z b : R} {J D e : ℝ}

variable {a : ℕ → R} {q : ℝ}

/-- Stationary mean coefficients, tested only where the pieces fit. -/
def Coefficients (row : Fin d → Law C) (z : R) (w : Stream C d → ℕ → ℕ → R)
    (N : ℕ) (a : ℕ → R) :=
  ∀ u k, u+k < N → mean (productLaw row) (scaledPiece z w N u k) = a k

theorem force_identity (hc : Coefficients row z w N a) (F : Stream C d → R)
    (hn : n < N) :
    Series.force a (blockMean row z F w N) n =
      ∑ k ∈ range (n+1), cov (productLaw row) (scaledPiece z w N (N-(n+1)) k)
        (ending z F w (N-(n-k)) N) := by
  unfold Series.force blockMean
  have eq : ending z F w (N-(n+1)) N =
      fun x => ∑ k ∈ range (n+1), scaledPiece z w N (N-(n+1)) k x *
        ending z F w (N-(n-k)) N x :=
    funext (decompose_ending hn z F w)
  rw [eq, mean_sum _ _ (fun k x => scaledPiece z w N (N-(n+1)) k x *
        ending z F w (N-(n-k)) N x), ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [cov, hc _ _ (by omega)]

omit [NormedAlgebra ℝ R] in
theorem scaled_mean (row : Fin d → Law C) (hz : ‖z‖ ≤ J) :
    l1 (productLaw row) (scaledPiece z w N u k) ≤
      J^(k+1) * l1 (productLaw row) (fun x => piece (w x) N u k) := by
  apply l1_compare
  intro x
  dsimp only [scaledPiece]
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)

theorem coefficient_tail (hw : WindowLaw row L w c N)
    (hc : Coefficients row z w N a) (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J)
    (hk : 0 < k) (hN : k < N) :
    ‖a k‖ ≤ J * L.prefactor * (J * L.speed)^k := by
  rw [← hc 0 k (by omega)]
  have rule := hw 0 (k+1) (by omega)
  have h := piece_mean rule (symbols_independent row _ c) N hk
  refine (mean_norm _ _).trans ((scaled_mean (w := w) (k := k) (u := 0) (N := N) row hz).trans ?_)
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hJ) _)).trans_eq ?_
  rw [Rates.prefactor, Rates.speed, mul_pow J, pow_succ]
  ring

omit [NormedAlgebra ℝ R] in
theorem ending_sup (hw : WindowLaw row L w c N) (h : EndsAt I F N l D)
    (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J) (hv : v ≤ N) (x : Stream C d) :
    ‖ending z F w v N x‖ ≤ scale L N J D := by
  have h0 := zero_le_one.trans hJ
  have h1 := (pow_le_pow_left₀ (norm_nonneg _) hz (N-v)).trans
    (pow_le_pow_right₀ hJ (Nat.sub_le _ _))
  have h2 := (product_bound (hw v (N-v) (by omega)) x).trans
    (pow_le_pow_right₀ L.base (Nat.sub_le _ _))
  rw [ending, norm_mul, norm_mul, norm_pow, scale, mul_right_comm (J^N)]
  exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg h0 _))
    (h.finalBound x) (norm_nonneg _) (mul_nonneg (pow_nonneg h0 _) (pow_nonneg L.H_pos.le _))

end Scan

end FlagRecovery.Pressure
