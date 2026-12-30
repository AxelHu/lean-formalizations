import ErrorMargins

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Real
variable {L : Rates} {N n j k l m t c : ℕ} {J D e δ M E G σ b κ η : ℝ}

/-- b is a common rate for the two input errors. G bounds both
    log |alphabet| and log(1/a). σ bounds log(a/r) from below. -/
structure Room (b G σ κ η : ℝ) : Prop where
  size : 0 < G
  decay : 0 < σ
  retain : 0 < κ
  short : κ ≤ 1/8
  radius : 0 < η
  tests : 5*G*κ + 8*η ≤ b
  pricing : 8*η ≤ σ*κ

theorem choose_room (hb : 0 < b) (hG : 0 < G) (hσ : 0 < σ) :
    ∃ κ η, Room b G σ κ η := by
  let κ := min (1/8) (b/(10*G))
  have hκ : 0 < κ := by unfold κ; positivity
  have hshort : κ ≤ 1/8 := min_le_left _ _
  have hk : κ * (10*G) ≤ b := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let η := min (b/16) (σ*κ/8)
  refine ⟨κ,η,hG,hσ,hκ,hshort,by unfold η; positivity,?_,?_⟩
  · have he : η ≤ b/16 := min_le_left _ _
    linarith
  have he : η ≤ σ*κ/8 := min_le_right _ _
  linarith

namespace Room
variable (h : Room b G σ κ η)
include h

theorem sigma : η/2 ≤ σ := by
  have := h.radius
  nlinarith [h.pricing, mul_le_mul_of_nonneg_left h.short h.decay.le]

theorem norm_growth (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ exp (η/2)) :
    r^(n+1) ≤ exp (η*n) := by
  refine (pow_le_pow_left₀ hr hr' _).trans ?_
  rw [← exp_nat_mul, exp_le_exp, Nat.cast_add, Nat.cast_one]
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [h.radius]

theorem small_power (hn : κ*n ≤ (k:ℝ)) (hr : L.ratio ≤ exp (-σ)) :
    L.ratio^k ≤ 1 / exp (η*n)^8 := by
  refine (pow_le_pow_left₀ L.ratio_pos.le hr _).trans ?_
  rw [← exp_nat_mul, ← exp_nat_mul, one_div, ← exp_neg, exp_le_exp]
  norm_num
  linarith [mul_le_mul_of_nonneg_left hn h.decay.le,
    mul_le_mul_of_nonneg_right h.pricing (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

theorem small_terminal (hm : 1 ≤ M) (he : e ≤ M*exp (-b*n)) :
    e ≤ M / exp (η*n)^7 := by
  apply he.trans
  rw [div_eq_mul_inv, ← exp_nat_mul, ← exp_neg]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hm)
  rw [exp_le_exp]
  norm_num
  have hb : 7*η ≤ b := by
    have := h.radius
    nlinarith [h.tests, mul_pos h.size h.retain]
  linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

theorem small_test (hm : 1 ≤ M) (hd : δ ≤ M*exp (-b*n))
    (hC : (c:ℝ) ≤ exp G) (ha : 1/L.a ≤ exp G)
    (hk : (k:ℝ) ≤ κ*n) (hl : (l:ℝ) ≤ κ*n) :
    δ * (c : ℝ)^(3*l+k) * (1/L.a)^k ≤ M / exp (η*n)^7 := by
  have mp := zero_lt_one.trans_le hm
  have ap := L.a_pos
  calc
    _ ≤ M*exp (-b*n) * exp G ^ (3*l+k) * exp G ^ k := by
      refine mul_le_mul (mul_le_mul hd (pow_le_pow_left₀ (Nat.cast_nonneg _) hC _)
        (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) ha _)
          (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul,
        mul_assoc, ← exp_add, mul_assoc, ← exp_add, div_eq_mul_inv, ← exp_neg]
      apply mul_le_mul_of_nonneg_left _ mp.le
      rw [exp_le_exp]
      norm_num
      have hs := mul_le_mul_of_nonneg_right h.tests (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
      linarith [mul_le_mul_of_nonneg_left hk h.size.le, mul_le_mul_of_nonneg_left hl h.size.le,
        mul_nonneg h.radius.le (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

end Room

end Scan

end FlagRecovery.Pressure
