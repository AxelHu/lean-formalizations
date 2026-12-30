import SmallParameters

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Real
variable {L : Rates} {N n j k l m t c : ℕ} {J D e δ M E G σ b κ η : ℝ}

def retained (κ : ℝ) (n : ℕ) := ⌊κ * n⌋₊

theorem speed_small (hr : L.ratio ≤ exp (-σ)) (ht : L.total ≤ exp (η/2))
    (hσ : η/2 ≤ σ) : L.speed ≤ 1 := by
  refine (mul_le_mul hr ht L.total_pos.le (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_one_iff]
  linarith

theorem build_margins (h : Room b G σ κ η) (hn : 8 ≤ n) (hl : (l:ℝ) ≤ κ*n)
    (hC : (c:ℝ) ≤ exp G) (ha : 1/L.a ≤ exp G)
    (hr : L.ratio ≤ exp (-σ)) (ht : L.total ≤ exp (η/2))
    (hm : 1 ≤ M) (hz : 1 ≤ J) (hz' : J ≤ exp (η/2))
    (hd : 0 ≤ D) (hd' : D ≤ M * exp (η*n))
    (he : e ≤ M*exp (-b*n)) (hδ : δ ≤ M*exp (-b*n)) :
    Margins L (n+1) (n/4) (retained κ n) l c J D e δ M (exp (η*n)) := by
  have hk := Nat.floor_le (mul_nonneg h.retain.le (Nat.cast_nonneg n : 0 ≤ (n:ℝ)))
  have hη := h.radius
  have hg := Real.one_le_exp (mul_nonneg hη.le (Nat.cast_nonneg n : 0 ≤ (n:ℝ)))
  have ht' := h.norm_growth (show 1 ≤ n by omega) L.total_pos.le ht
  refine ⟨hm,hg,hz,h.norm_growth (by omega) (zero_le_one.trans hz) hz',ht',hd,hd',
    speed_small hr ht h.sigma, h.small_terminal hm he, h.small_test hm hδ hC ha hk hl,?_,?_⟩
  · refine (h.small_power (n := n) ?_ hr).trans ?_
    · rw [Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hg (by decide : 7 ≤ 8))
  · have bound : κ * (n:ℝ) ≤ ↑(n/4 : ℕ) := by
      have h8 : (n:ℝ) ≤ 8 * ↑(n/4 : ℕ) := by
        exact_mod_cast (show n ≤ 8 * (n/4) by omega)
      linarith [mul_le_mul_of_nonneg_right h.short (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    rw [Rates.speed, mul_pow]
    have small := (pow_le_pow_right₀ (L.base.trans L.H_le) (by omega : n/4 ≤ n+1)).trans ht'
    refine (mul_le_mul (h.small_power bound hr) small
      (pow_nonneg L.total_pos.le _) (by positivity)).trans_eq ?_
    field_simp

theorem end_short (h : Room b G σ κ η) (hl : (l:ℝ) ≤ κ*n) :
    l ≤ n/2 ∧ n/2 + n/4 + l ≤ n := by
  have h8 : 8*l ≤ n := by
    have ha : 8*(l:ℝ) ≤ (n:ℝ) := by
      linarith [mul_le_mul_of_nonneg_right h.short (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    exact_mod_cast ha
  omega

end Scan

end FlagRecovery.Pressure
