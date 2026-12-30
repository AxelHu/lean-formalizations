import StationaryWindows
import TailForcing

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

variable {p : Law C} {τ : Equiv.Perm (Fin d)}

def tailError (L : Rates) (N t m l : ℕ) (J D q : ℝ) :=
  (N:ℝ) * (2 * forceScale L N l J D q * q^(N-m-t))

theorem tailError_nn (L : Rates) (N t m l : ℕ) (hJ : 1 ≤ J) (hD : 0 ≤ D)
    (hq : 0 < q) : 0 ≤ tailError L N t m l J D q :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (mul_nonneg (by norm_num) (force_nn L N l hJ hD hq)) (pow_nonneg hq.le _))

/-- Compare both endpoints to a single unconditioned full-length mean.
    The comparison uses no limit at infinity for the terminal mean. -/
theorem terminal_comparison (hw : WindowLaw (homogeneous p d) L w c (n+1))
    (hc : Coefficients (homogeneous p d) z w (n+1) a)
    (hshift : Shift w n τ) (F : ℕ → Stream C d → R)
    (hf : ∀ x, F n (x ∘ τ) = F (n+1) x)
    (h : EndsAt I (F (n+1)) (n+1) l D)
    (ht : m+t ≤ n) (hs : L.speed ≤ q) (hq : q ≤ 1) (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J)
    (small : ∀ j < n+1, Series.small a q (j+1)) :
    ∀ j, n ≤ j → j ≤ n+1 → TailEstimate (homogeneous p d) z
      (blockMean (homogeneous p d) z (F (n+1)) w (n+1) (n+1)) (F j) w m t j
      (tailError L (n+1) t m l J D q) := by
  have hp := L.speed_pos.trans_le hs
  have hc' := terminal_change hw hc h hs hq hJ hz small
  intro j hj hj' v _ hv
  have eq : mean (productLaw (homogeneous p d)) (ending z (F j) w v j) =
      blockMean (homogeneous p d) z (F (n+1)) w (n+1) (j-v) := by
    rcases (show j = n ∨ j = n+1 by omega) with hjn|hjn
    · subst j
      exact shift_ending p hshift F hf (by omega) z
    subst j
    rw [blockMean, Nat.sub_sub_self (show v ≤ n+1 by omega)]
  rw [eq]
  exact Series.compare hp hq (force_nn L _ _ hJ h.nonneg hp) hc'
    (show n+1-m-t ≤ j-v+1 by omega) (by omega)

end Scan

end FlagRecovery.Pressure
