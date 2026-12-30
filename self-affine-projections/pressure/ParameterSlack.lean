import SeriesFromWindows
import TerminalRate

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Real

variable {L : Rates} {N n t m k l c : ℕ} {J D A M q G σ β κ η : ℝ}

variable {U p s : ℝ}

def threshold (J U q : ℝ) :=
  min ((J-1)*(1-U)/J) (min ((1-U)^2/2) ((1-U)*(1-U/q)/(2*J)))

theorem threshold_pos (hj : 1 < J) (hu : 0 ≤ U) (hq : U < q) (hq' : q ≤ 1) :
    0 < threshold J U q := by
  have pj := zero_lt_one.trans hj
  have h₁ := sub_pos.mpr hj
  have h₂ := sub_pos.mpr (hq.trans_le hq')
  have h₃ := sub_pos.mpr ((div_lt_one (hu.trans_lt hq)).mpr hq)
  unfold threshold
  positivity

theorem parameters (hj : 1 < J) (hu : J*s ≤ U) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hq : U < q) (hq' : q ≤ 1) (h : p ≤ threshold J U q) :
    Series.Disk p s J ∧ Series.slack (J*p) (J*s) q ≤ 1/2 := by
  have pj := zero_lt_one.trans hj
  have pp := zero_le_one.trans hj.le
  have pjs := mul_nonneg pp hs
  have pu := pjs.trans hu
  have pq := pu.trans_lt hq
  have small := hu.trans_lt hq
  have gap := small.trans_le hq'
  have r1 := (div_lt_one pq).mpr hq
  have rs := (div_lt_one pq).mpr small
  have h₁ := sub_pos.mpr hj
  have h₂ := sub_pos.mpr (hq.trans_le hq')
  have h₃ := sub_pos.mpr r1
  have h₄ := sub_pos.mpr gap
  have h₅ := sub_pos.mpr rs
  obtain ⟨a,b⟩ := le_min_iff.mp h
  obtain ⟨b,hc⟩ := le_min_iff.mp b
  refine ⟨⟨hp,hs,hj.le,gap,?_,?_⟩,?_⟩
  · rw [add_comm, ← le_sub_iff_add_le, ← div_eq_mul_inv, div_le_iff₀ h₄, mul_comm J]
    exact ((le_div_iff₀ pj).mp a).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hu 1) h₁.le)
  · rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos h₄ _)]
    refine b.trans ?_
    rw [one_div, ← div_eq_inv_mul]
    gcongr
  unfold Series.slack
  rw [one_div, ← div_eq_mul_inv, div_le_iff₀ h₅]
  refine (mul_le_of_le_one_right (div_nonneg (mul_nonneg pp hp) h₄.le) rs.le).trans ?_
  rw [div_le_iff₀ h₄]
  have eq := (le_div_iff₀ (by positivity : 0 < 2 * J)).mp hc
  have a₁ : 1-U ≤ 1-J*s := by linarith
  have a₂ : 1-U/q ≤ 1-(J*s)/q := sub_le_sub_left (div_le_div_of_nonneg_right hu pq.le) _
  have comb := mul_le_mul a₁ a₂ h₃.le h₄.le
  linarith

def budget (η σ β : ℝ) := threshold (exp (η/2)) (exp (η-σ)) (exp (-32*β))

theorem room_bounds (room : Room β G σ κ η) (hb : 64*β ≤ σ) :
    1 < exp (η/2) ∧ exp (η-σ) < exp (-32*β) ∧ exp (-32*β) ≤ 1 := by
  have hp := room.radius
  have hβ : 8*η ≤ β := by nlinarith [room.tests, mul_pos room.size room.retain]
  rw [one_lt_exp_iff, exp_lt_exp, exp_le_one_iff]
  constructor
  · linarith
  constructor <;> linarith

theorem budget_pos (room : Room β G σ κ η) (hb : 64*β ≤ σ) :
    0 < budget η σ β := by
  obtain ⟨a,b,c⟩ := room_bounds room hb
  exact threshold_pos a (exp_pos _).le b c

theorem room_disk (room : Room β G σ κ η) (hb : 64*β ≤ σ)
    (hr : L.ratio ≤ exp (-σ)) (ht : L.total ≤ exp (η/2))
    (hp : L.prefactor ≤ budget η σ β) :
    Series.Disk L.prefactor L.speed (exp (η/2)) ∧
    Series.slack (exp (η/2)*L.prefactor) (exp (η/2)*L.speed) (exp (-32*β)) ≤ 1/2 ∧
    exp (η/2)*L.speed < exp (-32*β) := by
  obtain ⟨a,b,c⟩ := room_bounds room hb
  have hU : exp (η/2)*L.speed ≤ exp (η-σ) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hr ht L.total_pos.le (exp_pos _).le)
      (exp_pos (η/2)).le).trans_eq ?_
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have h := parameters a hU L.speed_pos.le L.prefactor_nn b c hp
  exact ⟨h.1,h.2,hU.trans_lt b⟩

end Scan

end FlagRecovery.Pressure
