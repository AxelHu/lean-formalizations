import CrossingBounds

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {C R : Type*} [Fintype C] [NormedField R] [NormedAlgebra ℝ R]
  {d N m n j l k t u v : ℕ} {row : Fin d → Law C} {c : C} {L : Rates}
  {w : Stream C d → ℕ → ℕ → R} {I F : Stream C d → R}
  {z b : R} {J D e : ℝ}

/-- This hypothesis is solely about the unconditioned terminal
    expectation. The fixed value b is shared by both comparisons. -/
def TailEstimate (row : Fin d → Law C) (z b : R) (F : Stream C d → R)
    (w : Stream C d → ℕ → ℕ → R) (m t j : ℕ) (e : ℝ) :=
  ∀ v, m < v → v ≤ m+t →
    ‖mean (productLaw row) (ending z F w v j) - b‖ ≤ e

/-- The replacement omits the right endpoint j. -/
def replacement (row : Fin d → Law C) (z b : R) (I : Stream C d → R)
    (w : Stream C d → ℕ → ℕ → R) (N m t u v : ℕ) : Stream C d → R :=
  if u ≤ m ∧ m < v ∧ v-u ≤ t then
    fun x => cond row m (leading z I w N u v) x * b
  else 0

theorem short_bound (hw : WindowLaw row L w c N) (hs : L.speed ≤ 1)
    (h : EndsAt I F j l D) (hj : j ≤ N) (hu : u ≤ m) (hv : m < v)
    (hl : l ≤ m) (ht : m+t+l ≤ j) (hsmall : v-u ≤ t)
    (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J) (he : 0 ≤ e)
    (tail : TailEstimate row z b F w m t j e) :
    l1 (productLaw row) (cond row m (bridge z I F w N m j u v) -
      replacement row z b I w N m t u v) ≤ e * (scale L N J D * (1+L.prefactor)) := by
  have hlead := lead_mean hw hs (by omega : u < v) (by omega) h hJ hz
  have hlead' := (cond_l1 row m _).trans hlead
  apply le_trans _ (mul_le_mul_of_nonneg_left hlead' he)
  apply l1_compare
  intro x
  rw [Pi.sub_apply, bridge, if_pos ⟨hu,hv,by omega⟩, replacement,
    if_pos ⟨hu,hv,hsmall⟩]
  rw [separate row hv.le
    (past_leading hw (by omega : u < v) (by omega) h.start (by omega) z)
    (future_ending hw hj h.finalW (by omega : v ≤ j-l) z)]
  rw [← mul_sub, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (tail v hv (by omega)) (norm_nonneg _)

theorem long_bound (hw : WindowLaw row L w c N) (hs : L.speed ≤ 1)
    (h : EndsAt I F j l D) (hj : j ≤ N) (hu : u ≤ m) (hv : m < v) (hvj : v ≤ j)
    (ht : 0 < t) (hbig : t < v-u) (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J) (b : R) :
    l1 (productLaw row) (cond row m (bridge z I F w N m j u v) -
      replacement row z b I w N m t u v) ≤
      scale L N J (D*D) * (L.prefactor * L.speed ^ t) := by
  rw [replacement, if_neg (by omega), sub_zero, bridge, if_pos ⟨hu,hv,hvj⟩]
  refine (cond_l1 _ _ _).trans ?_
  have hmean := big_piece hw hs (hvj.trans hj) ht hbig
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmean (scale_nn L N hJ (mul_self_nonneg D)))
  exact l1_compare (across_sup hw (by omega : u < v) hvj hj h hJ hz)

def oneError (L : Rates) (N t : ℕ) (J D e : ℝ) :=
  e * (scale L N J D * (1+L.prefactor)) +
    scale L N J (D*D) * (L.prefactor * L.speed ^ t)

theorem replace_bound (hw : WindowLaw row L w c N) (hs : L.speed ≤ 1)
    (h : EndsAt I F j l D) (hj : j ≤ N) (hl : l ≤ m) (ht : m+t+l ≤ j)
    (ht' : 0 < t) (hJ : 1 ≤ J) (hz : ‖z‖ ≤ J) (he : 0 ≤ e)
    (tail : TailEstimate row z b F w m t j e) (u v : ℕ) :
    l1 (productLaw row) (cond row m (bridge z I F w N m j u v) -
      replacement row z b I w N m t u v) ≤ oneError L N t J D e := by
  have h₁ := mul_nonneg he (mul_nonneg (scale_nn L N hJ h.nonneg)
    (add_nonneg zero_le_one L.prefactor_nn))
  have h₂ := mul_nonneg (scale_nn L N hJ (mul_self_nonneg D))
    (mul_nonneg L.prefactor_nn (pow_nonneg L.speed_pos.le t))
  by_cases hv : u ≤ m ∧ m < v ∧ v ≤ j
  · by_cases hsmall : v-u ≤ t
    · exact (short_bound hw hs h hj hv.1 hv.2.1 hl ht hsmall hJ hz he tail).trans
        (le_add_of_nonneg_right h₂)
    exact (long_bound hw hs h hj hv.1 hv.2.1 hv.2.2 ht' (lt_of_not_ge hsmall) hJ hz b).trans
      (le_add_of_nonneg_left h₁)
  rw [bridge, if_neg hv, map_zero, replacement, if_neg (by omega), sub_zero]
  apply l1_le
  intro x
  rw [Pi.zero_apply, norm_zero]
  exact add_nonneg h₁ h₂

end Scan

end FlagRecovery.Pressure
