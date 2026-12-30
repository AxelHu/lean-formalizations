import CutDecomposition
import PieceBounds

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {C R : Type*} [Fintype C] [NormedField R]
  {d N m n j l k t u v : ℕ} {row : Fin d → Law C} {c : C} {L : Rates}
  {w : Stream C d → ℕ → ℕ → R} {I F : Stream C d → R}
  {z b : R} {J D e : ℝ}

theorem l1_compare {Ω : Type*} [Fintype Ω] {P : Law Ω} {g f : Ω → R} {a : ℝ}
    (h : ∀ x, ‖f x‖ ≤ a * ‖g x‖) :
    l1 P f ≤ a * l1 P g := by
  unfold l1
  rw [← avg_mul]
  exact avg_le P h

def scale (L : Rates) (N : ℕ) (J D : ℝ) := J ^ N * D * L.H ^ N

theorem scale_nn (L : Rates) (N : ℕ) (hJ : 1 ≤ J) (hD : 0 ≤ D) :
    0 ≤ scale L N J D := mul_nonneg
  (mul_nonneg (pow_nonneg (zero_le_one.trans hJ) _) hD)
  (pow_nonneg L.H_pos.le _)

theorem lead_sup (hw : WindowLaw row L w c N) (huv : u < v) (hv : v ≤ N)
    (h : EndsAt I F j l D) (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J) (x : Stream C d) :
    ‖leading z I w N u v x‖ ≤ scale L N J D * ‖piece (w x) N u (v-u-1)‖ := by
  have hw' := (product_bound (hw 0 u (by omega)) x).trans
    (pow_le_pow_right₀ L.base (by omega : u ≤ N))
  have hpow := (pow_le_pow_left₀ (norm_nonneg _) hz v).trans (pow_le_pow_right₀ hJ hv)
  rw [leading, norm_mul, norm_mul, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hn : 0 ≤ J^N := pow_nonneg (zero_le_one.trans hJ) _
  exact mul_le_mul (mul_le_mul hpow (h.startBound x) (norm_nonneg _) hn)
    hw' (norm_nonneg _) (mul_nonneg hn h.nonneg)

theorem lead_mean (hw : WindowLaw row L w c N) (hs : L.speed ≤ 1)
    (huv : u < v) (hv : v ≤ N) (h : EndsAt I F j l D) (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J) :
    l1 (productLaw row) (leading z I w N u v) ≤
      scale L N J D * (1 + L.prefactor) :=
  (l1_compare (g := fun x => piece (w x) N u (v-u-1))
    (lead_sup hw huv hv h hJ hz)).trans
      (mul_le_mul_of_nonneg_left (any_piece hw hs hv huv) (scale_nn L N hJ h.nonneg))

theorem across_sup (hw : WindowLaw row L w c N)
    (huv : u < v) (hv : v ≤ j) (hj : j ≤ N)
    (h : EndsAt I F j l D) (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J) (x : Stream C d) :
    ‖leading z I w N u v x * ending z F w v j x‖ ≤
      scale L N J (D*D) * ‖piece (w x) N u (v-u-1)‖ := by
  have hr : ‖product (w x) 0 u * product (w x) v (j-v)‖ ≤ L.H ^ N := by
    rw [norm_mul]
    refine (mul_le_mul (product_bound (hw 0 u (by omega)) x)
      (product_bound (hw v (j-v) (by omega)) x)
      (norm_nonneg _) (pow_nonneg L.H_pos.le _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ L.base (by omega)
  have he := (ends_bound h hz x).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hJ hj) (mul_self_nonneg D))
  have eq : leading z I w N u v x * ending z F w v j x =
      ends z I F j x * (product (w x) 0 u * product (w x) v (j-v)) *
        piece (w x) N u (v-u-1) := by
    rw [leading, ending, ends, show z^j = z^v * z^(j-v) by
      rw [← pow_add, Nat.add_sub_of_le hv]]
    ring
  rw [eq, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul he hr (norm_nonneg _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hJ) _) (mul_self_nonneg _))) (norm_nonneg _)

end Scan

end FlagRecovery.Pressure
