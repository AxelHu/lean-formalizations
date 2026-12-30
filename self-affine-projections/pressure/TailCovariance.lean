import ErrorMargins
import TailRenewal
import ScalarRoot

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

def envelope (L : Rates) (N : ℕ) (J D : ℝ) := 4 * J^N * scale L N J D

theorem envelope_nn (L : Rates) (N : ℕ) (hJ : 1 ≤ J) (hD : 0 ≤ D) :
    0 ≤ envelope L N J D := mul_nonneg
  (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hJ) _))
  (scale_nn L N hJ hD)

omit [NormedAlgebra ℝ R] in
theorem piece_weight (hw : WindowLaw row L w c N) (hs : L.speed ≤ q) (hq : q ≤ 1)
    (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J) (hu : u+k < N) :
    l1 (productLaw row) (scaledPiece z w N u k) ≤ J^N * (2*q^k) := by
  refine (scaled_mean row hz).trans
    (mul_le_mul (pow_le_pow_right₀ hJ (by omega)) ?_ (l1_nonneg _ _)
      (pow_nonneg (zero_le_one.trans hJ) _))
  have hp := L.prefactor_le (hs.trans hq)
  by_cases h : k = 0
  · subst k
    have h₀ := any_piece (v := u+1) (u := u) hw (hs.trans hq) (by omega) (by omega)
    rw [show u+1-u-1=0 by omega] at h₀
    rw [pow_zero, mul_one]
    exact h₀.trans (by linarith)
  have h' := piece_mean (hw u (k+1) (by omega)) (symbols_independent row _ c) N
    (Nat.pos_of_ne_zero h)
  exact h'.trans (mul_le_mul (show L.prefactor ≤ 2 by linarith)
    (pow_le_pow_left₀ L.speed_pos.le hs k) (pow_nonneg L.speed_pos.le _) (by norm_num))

theorem cov_bound (hw : WindowLaw row L w c N)
    (h : EndsAt I F N l D) (hs : L.speed ≤ q) (hq : q ≤ 1)
    (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J) (hu : u+k < N) (hv : v ≤ N) :
    ‖cov (productLaw row) (scaledPiece z w N u k) (ending z F w v N)‖ ≤
      envelope L N J D * q^k := by
  let P := productLaw row
  let f := scaledPiece z w N u k
  let g := ending z F w v N
  let A := scale L N J D
  have hg : ∀ x, ‖g x‖ ≤ A := ending_sup hw h hJ hz hv
  have hfg : l1 P (fun x => f x * g x) ≤ l1 P f * A := by
    rw [mul_comm]
    apply l1_compare
    intro x
    dsimp only
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _)
  refine (cov_norm P f g hfg hg le_rfl).trans ?_
  have hm : l1 P f ≤ J^N * (2*q^k) := piece_weight hw hs hq hJ hz hu
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm
    (scale_nn L N hJ h.nonneg)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold envelope
  ring

theorem cov_scaled (hw : WindowLaw row L w c N) (h : EndsAt I F N l D)
    (hs : L.speed ≤ q) (hq : q ≤ 1) (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J)
    (hn : n < N) (hk : k ≤ n) :
    ‖cov (productLaw row) (scaledPiece z w N (N-(n+1)) k)
      (ending z F w (N-(n-k)) N)‖ * q^(l+1) ≤ envelope L N J D * q^(n+1) := by
  have hp := L.speed_pos.trans_le hs
  have hb := envelope_nn L N hJ h.nonneg
  by_cases hf : N-(n-k) ≤ N-l
  · rw [cov_zero hw z h (by omega) hf, norm_zero, zero_mul]
    exact mul_nonneg hb (pow_nonneg hp.le _)
  refine (mul_le_mul_of_nonneg_right (cov_bound hw h hs hq hJ hz (by omega) (by omega))
    (pow_nonneg hp.le _)).trans ?_
  rw [mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hq (by omega)) hb

end Scan

end FlagRecovery.Pressure
