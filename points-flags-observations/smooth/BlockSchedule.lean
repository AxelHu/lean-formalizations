import Depth

noncomputable section
namespace FlagRecovery.Smooth
open Filter
open scoped Topology

/-! Two alternating types of steps. Every block outweighs a past
cost growing quadratically in the level. -/
namespace Schedule

def start : ℕ → ℕ
  | 0 => 0
  | n+1 => (start n + 2)^3

theorem next (n : ℕ) : start n < start (n+1) := by
  rw [start]
  nlinarith [Nat.zero_le (start n ^ 2),Nat.zero_le (start n ^ 3)]

theorem strict : StrictMono start := strictMono_nat_of_lt_succ next

theorem large (n : ℕ) : n ≤ start n := strict.id_le n

def first (n : ℕ) : Prop :=
  ∃ j, start (2*j) ≤ n ∧ n < start (2*j+1)

theorem second {j n : ℕ} (h₁ : start (2*j+1) ≤ n) (h₂ : n < start (2*j+2)) :
    ¬first n := by
  rintro ⟨k,hk,hk'⟩
  have ha := strict.lt_iff_lt.mp (hk.trans_lt h₂)
  have hb := strict.lt_iff_lt.mp (h₁.trans_lt hk')
  omega

theorem dominates {γ ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, start j * (γ + start j) ≤ ε * (start (j+1) : ℝ) := by
  filter_upwards [strict.tendsto_atTop.eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop γ)),
    strict.tendsto_atTop.eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / ε)))] with j h₁ h₂
  rw [start]
  push_cast
  have hp := Nat.cast_nonneg (α := ℝ) (start j)
  have h₃ := (div_le_iff₀' he).mp h₂
  have h₄ := mul_le_mul_of_nonneg_left h₁ hp
  have h₅ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg (start j : ℝ))
  have h₆ : (start j : ℝ)^3 ≤ ((start j : ℝ)+2)^3 := by nlinarith [sq_nonneg (start j : ℝ)]
  linarith [mul_le_mul_of_nonneg_left h₆ he.le]
end Schedule
end FlagRecovery.Smooth
