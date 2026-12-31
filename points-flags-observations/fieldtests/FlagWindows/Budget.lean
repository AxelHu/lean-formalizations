import FlagWindows.Pricing
import FlagWindows.Slack

/-! # Fitting all errors into an arbitrarily small block allowance -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagWindows
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Constants

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

variable {β C A₀ A₁ : ℝ}

def flat (d : ℕ) :=
  FlagTiles.price d 1 + (d:ℝ)^2*log (1+2*d)

lemma terminal_price (d : ℕ) (hh : 0 ≤ H) :
    endPrice d (exp H) 2 ≤ flat d + 2*(d:ℝ)^2*H := by
  have he : 1+2*((d:ℝ)*(exp H*exp H)) ≤ (1+2*d)*exp (2*H) := by
    rw [two_mul H,exp_add,add_mul,one_mul]
    have he := Real.one_le_exp (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hh)
    rw [two_mul H,exp_add] at he
    linarith only [he]
  rw [endPrice]
  refine (FlagTiles.price_le (le_add_of_nonneg_right (by positivity))).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) he) (sq_nonneg (d:ℝ)))).trans_eq ?_
  rw [log_mul (by positivity) (exp_ne_zero _),log_exp]
  unfold flat
  ring

def extraBase (d : ℕ) := FlagTrials.base d + (d:ℝ)^2*log 4

lemma extra_price (d : ℕ) (hh : 0 ≤ H) :
    conversion d H ≤ extraBase d + (d:ℝ)^2*H := by
  have h₀ : 0 ≤ log 4 + H := add_nonneg (log_nonneg (by norm_num)) hh
  have ht := rescale_price d h₀
  rw [exp_add,exp_log (by norm_num : (0:ℝ) < 4)] at ht
  exact ht.trans_eq (by unfold extraBase; ring)

def fixedTrack (d : ℕ) (ρ : ℝ) := 1 + constant d * (1/(1-exp (-ρ)))

lemma linear_price (d : ℕ) (C ρ H : ℝ) :
    C * trackingCost d ρ H = C * fixedTrack d ρ + (2*C/ρ)*H := by
  unfold trackingCost fixedTrack
  ring

lemma free (hβ : 0 < β) (c : ℝ) (h : 0 < ε) :
    ∀ᶠ n in atTop, c ≤ ε*Angular.block β n := small hβ ((growth hβ).const_div_atTop c) h

lemma inexpensive (d : ℕ) (hβ : 0 < β) (h : 0 < ε) :
    ∀ᶠ n in atTop, tests d n ≤ ε*Angular.block β n :=
  small hβ (negligible hβ (Eventually.of_forall (poly d))) h

end Constants

section Budget

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

variable {β C : ℝ}

structure Affordable (d : ℕ) (C ρ H h m : ℝ) : Prop where
  last : endPrice d (exp H) 2 + h ≤ m
  compare : conversion d H + h ≤ m
  score : C * trackingCost d ρ H + h ≤ m
  test : h ≤ m

lemma pay {a s η y z : ℝ} (ha : a ≤ ε/3*m) (hs : s ≤ y)
    (hm : 0 ≤ m) (hd : 0 ≤ η) (hy : y*η ≤ ε/3) (hz : z ≤ ε/3*m) :
    a+s*(η*m)+z ≤ ε*m := by
  have ht := (mul_le_mul_of_nonneg_right hs hd).trans hy
  linarith only [ha,hz,mul_le_mul_of_nonneg_right ht hm]

lemma affordable (d : ℕ) (hβ : 0 < β) (hρ : 0 < ρ) (hC : 0 ≤ C) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
      Affordable d C ρ (η*Angular.block β n) (tests d n) (ε*Angular.block β n) := by
  let s := 2*(d:ℝ)^2 + 2*C/ρ
  have hs : 0 ≤ s := by unfold s; positivity
  let η := ε/3 / (s+1)
  have hd : 0 < η := by positivity
  have hy : s*η ≤ ε/3 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  have he' : 0 < ε/3 := by positivity
  refine ⟨η,hd,?_⟩
  filter_upwards [free hβ (flat d) he',free hβ (extraBase d) he',
    free hβ (C * fixedTrack d ρ) he',inexpensive d hβ he'] with n hn hm hb ht
  let m := (Angular.block β n:ℝ)
  have h₀ : 0 ≤ m := Nat.cast_nonneg _
  have h₁ : 2*(d:ℝ)^2 ≤ s := le_add_of_nonneg_right (by positivity)
  have h₂ : (d:ℝ)^2 ≤ s := le_trans (by nlinarith [sq_nonneg (d:ℝ)]) h₁
  have h₃ : 2*C/ρ ≤ s := le_add_of_nonneg_left (by positivity)
  refine ⟨?_,?_,?_,ht.trans (mul_le_mul_of_nonneg_right (by linarith) h₀)⟩
  · exact (add_le_add (terminal_price d (mul_nonneg hd.le h₀)) le_rfl).trans
      (pay hn h₁ h₀ hd.le hy ht)
  · exact (add_le_add (extra_price d (mul_nonneg hd.le h₀)) le_rfl).trans
      (pay hm h₂ h₀ hd.le hy ht)
  rw [linear_price]
  exact pay hb h₃ h₀ hd.le hy ht

end Budget

end FlagWindows
end
