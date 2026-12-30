import CommonCut
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Real
variable {L : Rates} {N n j k l m t c : ℕ} {J D e δ M E G σ b κ η : ℝ}

structure Margins (L : Rates) (N t k l c : ℕ) (J D e δ M E : ℝ) : Prop where
  big : 1 ≤ M
  growth : 1 ≤ E
  z : 1 ≤ J
  zpow : J ^ N ≤ E
  total : L.total ^ N ≤ E
  nonneg : 0 ≤ D
  ends : D ≤ M*E
  normal : L.speed ≤ 1
  terminal : e ≤ M / E^7
  cylinder : δ * (c : ℝ)^(3*l+k) * (1/L.a)^k ≤ M / E^7
  price : L.ratio^(k+1) ≤ 1 / E^7
  pieces : L.speed^t ≤ 1 / E^7

theorem Rates.H_le (L : Rates) : L.H ≤ L.total := le_add_of_nonneg_right L.first_nn

theorem Rates.prefactor_le (L : Rates) (h : L.speed ≤ 1) : L.prefactor ≤ 1 := by
  have htot : L.first ≤ L.total := le_add_of_nonneg_left L.H_pos.le
  exact (mul_le_mul_of_nonneg_left htot L.ratio_pos.le).trans h

namespace Margins
variable (h : Margins L N t k l c J D e δ M E)
include h

theorem obs (hj : j ≤ N) :
    E^3 * obsError L j k l c J D δ ≤ 3 * M^3 := by
  have hE : 0 < E := zero_lt_one.trans_le h.growth
  have hM : 0 < M := zero_lt_one.trans_le h.big
  have hD := h.nonneg
  have hJ := zero_lt_one.trans_le h.z
  have ht := L.total_pos
  have h1 := (pow_le_pow_right₀ h.z hj).trans h.zpow
  have h2 := (pow_le_pow_right₀ (L.base.trans L.H_le) hj).trans h.total
  have sm : δ * (c : ℝ)^(3*l+k) * (1/L.a)^k + 2 * L.ratio^(k+1) ≤
      (M+2) / E^7 := by
    refine (add_le_add h.cylinder (mul_le_mul_of_nonneg_left h.price
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
    ring
  calc
    _ = (δ * (c : ℝ)^(3*l+k) * (1/L.a)^k + 2 * L.ratio^(k+1)) *
        (J^j * (D*D) * L.total^j * E^3) := by unfold obsError projectionError; ring
    _ ≤ ((M+2) / E^7) * (E * (M*E*(M*E)) * E * E^3) := by
      refine mul_le_mul sm ?_ (by positivity) (by positivity)
      have hd := h.ends
      gcongr
    _ = (M+2)*M^2 := by field_simp
    _ ≤ 3*M^3 := by nlinarith [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr h.big)]

theorem piece :
    E^3 * oneError L N t J D e ≤ 3 * M^3 := by
  have hE : 0 < E := zero_lt_one.trans_le h.growth
  have hM : 0 < M := zero_lt_one.trans_le h.big
  have hD := h.nonneg
  have hJ := zero_lt_one.trans_le h.z
  have ht := L.H_pos
  have h0 := L.prefactor_nn
  have hp := L.prefactor_le h.normal
  have h1 := h.zpow
  have h2 := (pow_le_pow_left₀ L.H_pos.le L.H_le N).trans h.total
  have hd := h.ends
  have he : e ≤ (M*E)/E^7 := h.terminal.trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right hM.le h.growth) (by positivity))
  calc
    _ ≤ E^3 * (((M*E)/E^7) * (E*(M*E)*E * (1+1)) +
            E*((M*E)*(M*E))*E * (1 * (1 / E^7))) := by
      unfold oneError scale
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · refine mul_le_mul he ?_ (by positivity) (by positivity)
        gcongr
      · have hs := L.speed_pos
        have hb := h.pieces
        gcongr
    _ = 3*M^2 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h.big (by decide : 2 ≤ 3)) (by norm_num)

theorem full (hj : j ≤ N) :
    E^3 * fullError L N t j k l c J D e δ ≤
      3 * M^3 * (1 + ((N : ℝ)+1)^2) := by
  rw [fullError, cutError, mul_add, mul_left_comm (E^3), mul_add, mul_one,
    mul_comm (3*M^3) (((N:ℝ)+1)^2)]
  exact add_le_add (h.obs hj) (mul_le_mul_of_nonneg_left h.piece (sq_nonneg _))

end Margins

end Scan

end FlagRecovery.Pressure
