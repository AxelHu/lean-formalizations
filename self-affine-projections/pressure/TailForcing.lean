import TailCovariance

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

def forceScale (L : Rates) (N l : ℕ) (J D q : ℝ) :=
  ((N:ℝ)+1) * envelope L N J D / q^(l+1)

theorem force_nn (L : Rates) (N l : ℕ) (hJ : 1 ≤ J) (hD : 0 ≤ D) (hq : 0 < q) :
    0 ≤ forceScale L N l J D q :=
  div_nonneg (mul_nonneg (by positivity) (envelope_nn L N hJ hD)) (pow_nonneg hq.le _)

theorem initial (hw : WindowLaw row L w c N) (h : EndsAt I F N l D)
    (hs : L.speed ≤ q) (hq : q ≤ 1) (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J) :
    ‖blockMean row z F w N 0‖ ≤ 2 * forceScale L N l J D q := by
  have hp := L.speed_pos.trans_le hs
  have hn := force_nn L N l hJ h.nonneg hp
  have hb := envelope_nn L N hJ h.nonneg
  have h₁ := (mean_norm _ _).trans (l1_le (productLaw row)
    (ending_sup hw h hJ hz (Nat.sub_le N 0)))
  refine h₁.trans ?_
  calc
    _ ≤ envelope L N J D := le_mul_of_one_le_left (scale_nn L N hJ h.nonneg)
      (by nlinarith [one_le_pow₀ (n := N) hJ])
    _ ≤ ((N:ℝ)+1) * envelope L N J D := le_mul_of_one_le_left hb
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
    _ ≤ forceScale L N l J D q := by
      rw [forceScale, le_div_iff₀ (pow_pos hp _)]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) hb)
        (pow_le_one₀ hp.le hq)
    _ ≤ 2 * forceScale L N l J D q := by linarith

theorem forcing (hw : WindowLaw row L w c N) (hc : Coefficients row z w N a)
    (h : EndsAt I F N l D) (hs : L.speed ≤ q) (hq : q ≤ 1)
    (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J) (hn : n < N) :
    ‖Series.force a (blockMean row z F w N) n‖ ≤ forceScale L N l J D q * q^(n+1) := by
  have hp := L.speed_pos.trans_le hs
  have hb := envelope_nn L N hJ h.nonneg
  rw [force_identity hc F hn, forceScale, div_mul_eq_mul_div,
    le_div_iff₀ (pow_pos hp _)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hp.le _)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun k hk => cov_scaled hw h hs hq hJ hz hn
    (Nat.le_of_lt_succ (mem_range.mp hk)))).trans ?_
  rw [sum_const, nsmul_eq_mul, card_range, ← mul_assoc, Nat.cast_succ]
  have hc' : (n:ℝ) ≤ (N:ℝ) := by exact_mod_cast hn.le
  gcongr

theorem terminal_change (hw : WindowLaw row L w c N) (hc : Coefficients row z w N a)
    (h : EndsAt I F N l D) (hs : L.speed ≤ q) (hq : q ≤ 1)
    (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J)
    (small : ∀ j < N, Series.small a q (j+1)) :
    ∀ j ≤ N, ‖Series.change (blockMean row z F w N) j‖ ≤
      2 * forceScale L N l J D q * q^j := by
  have hp := L.speed_pos.trans_le hs
  exact Series.change_bound hp (force_nn L N l hJ h.nonneg hp)
    (initial hw h hs hq hJ hz) small (fun _ hn => forcing hw hc h hs hq hJ hz hn)

end Scan

end FlagRecovery.Pressure
