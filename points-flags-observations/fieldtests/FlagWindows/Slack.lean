import FlagWindows.Decay

/-! # From square-root increment estimates to pathwise slack -/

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

section Slack

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

variable {D β : ℝ}

def Stable (F : Ω → Frame d) (T : Ω → Ω) (x : Ω) (w : ℕ → Block d)
    (D ρ β : ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (t:ℝ) ≤ D*n →
    burden F (T^[t] x) ≤ exp (η * Angular.block β n) ∧
      envelope w ρ (η * Angular.block β n) t

/-- One only needs the one-sided increment estimate. Its error may
depend on the interval length through a square root. -/
def Controls (F : Ω → Frame d) (T : Ω → Ω) (x : Ω) (w : ℕ → Block d)
    (D ρ L : ℝ) (n : ℕ) :=
  ∀ t : ℕ, (t:ℝ) ≤ D*n →
    burden F (T^[t] x) ≤ exp (L*log (n+2)) ∧
    ∀ j ≤ t, Gap (w t) (w j) (exp
      (-2*ρ*((t:ℝ)-j) + L*(√((t:ℝ)-j)*log (n+2)+log (n+2)^2)))

lemma absorb (hρ : 0 < ρ) {r l L : ℝ} (hr : 0 ≤ r) :
    -2*ρ*r + L*(√r*l+l^2) ≤ (L^2/(4*ρ)+L)*l^2-ρ*r := by
  have h₀ : (L^2/(4*ρ))*(4*ρ) = L^2 := div_mul_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*ρ)
  have h₁ := congrArg (fun s : ℝ ↦ s*l^2) h₀
  have h₂ := congrArg (fun s : ℝ ↦ (4*ρ^2)*s) (Real.sq_sqrt hr)
  dsimp only at h₁ h₂
  linarith only [h₁,h₂,sq_nonneg (2*ρ*√r-L*l)]

lemma log_limit (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ log ((n:ℝ)+2)/(n:ℝ)^β) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ ↦ log (n:ℝ)/(n:ℝ)^β) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hu := ((growth hβ).const_div_atTop (log 3)).add he
  rw [add_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (log_nonneg
    (by linarith only [Nat.cast_nonneg (α := ℝ) n])) (by positivity)) ?_ hu
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hl := Real.log_le_log (by positivity : (0:ℝ) < n+2)
    (show (n:ℝ)+2 ≤ 3*n by linarith)
  rw [Real.log_mul (by norm_num) hp.ne'] at hl
  rw [← add_div]
  exact div_le_div_of_nonneg_right hl (by positivity)

lemma square_limit (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ log ((n:ℝ)+2)^2/(n:ℝ)^β) atTop (𝓝 0) := by
  have hu := (log_limit (by positivity : 0 < β/2)).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_pow,pow_two ((n:ℝ) ^ (β/2)),← Real.rpow_add (by positivity),add_halves]

lemma small {g : ℕ → ℝ} (hβ : 0 < β)
    (hg : Tendsto (fun n ↦ g n / (n:ℝ)^β) atTop (𝓝 0)) (he : 0 < ε) :
    ∀ᶠ n in atTop, g n ≤ ε * Angular.block β n := by
  filter_upwards [large_block hβ,hg.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)),
    eventually_gt_atTop 0] with n hn hh h₀
  have hv := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)^β)).mp hh
  linarith only [hv,mul_le_mul_of_nonneg_left hn.2 he.le]

lemma scaled_small {g : ℕ → ℝ} (hβ : 0 < β) (C : ℝ)
    (hg : Tendsto (fun n ↦ g n / (n:ℝ)^β) atTop (𝓝 0)) (he : 0 < ε) :
    ∀ᶠ n in atTop, C*g n ≤ ε * Angular.block β n := by
  apply small hβ _ he
  simpa only [mul_zero,mul_div_assoc] using hg.const_mul C

omit [MeasurableSpace Ω] in
theorem stable {L : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (h : ∀ᶠ n in atTop, Controls F T x w D ρ L n) :
    Stable F T x w D ρ β := by
  intro η hη
  filter_upwards [h,scaled_small hβ L (log_limit hβ) hη,
    scaled_small hβ (L^2/(4*ρ)+L) (square_limit hβ) hη] with n hn ht hl t hu
  refine ⟨(hn t hu).1.trans (exp_le_exp.mpr ht),?_⟩
  intro j hj
  have hh := absorb (L := L) (l := log ((n:ℝ)+2)) hρ (sub_nonneg.mpr
    (Nat.cast_le (α := ℝ) |>.mpr hj))
  exact enlarge ((hn t hu).2 j hj) (exp_le_exp.mpr (hh.trans (sub_le_sub hl le_rfl)))

end Slack

end FlagWindows
end
