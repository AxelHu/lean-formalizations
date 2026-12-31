import Angular.Choices

/-! # From polynomial block length to negligible aggregate losses -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Angular
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe Readings
open scoped Matrix.Norms.Operator

section ShortLength

variable {β : ℝ} {N K : ℕ → ℕ} {d : ℕ}

def block (β : ℝ) (n : ℕ) : ℕ := ⌊(n:ℝ)^β⌋₊

theorem growth (hβ : 0 < β) : Tendsto (fun n : ℕ ↦ (n:ℝ)^β) atTop atTop :=
  (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop

theorem large_block (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, 0 < (block β n : ℝ) ∧ (n:ℝ)^β ≤ 2 * block β n := by
  filter_upwards [(growth hβ).eventually (eventually_ge_atTop (2:ℝ))] with n hn
  unfold block
  have he := Nat.lt_floor_add_one ((n:ℝ)^β)
  constructor <;> linarith

theorem negligible (hβ : 0 < β) (h : ∀ᶠ n in atTop, N n + 1 ≤ (n+2)^d) :
    Tendsto (fun n ↦ priceAt n (N n) / ((n:ℝ)^β)) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ ↦ log (n:ℝ)/(n:ℝ)^β) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hn := (growth hβ).const_div_atTop (log 4+(d+2:ℝ)*log 3)
  have hu := hn.add (he.const_mul (d+2:ℝ))
  rw [mul_zero,add_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    div_nonneg (price_nn _ _) (by positivity)) ?_ hu
  filter_upwards [h,eventually_ge_atTop 1] with n hn h₁
  have h₀ : 1 ≤ (n:ℝ) := by exact_mod_cast h₁
  have hp : (0:ℝ) < n := by linarith
  have hl := Real.log_le_log (by positivity : (0:ℝ) < n+2)
    (show (n:ℝ)+2 ≤ 3*n by linarith)
  rw [Real.log_mul (by norm_num) hp.ne'] at hl
  rw [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (price_le hn).trans (by
    linarith only [mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ d+2)])

end ShortLength

section Rates

variable {β : ℝ} {N K : ℕ → ℕ} {d : ℕ}

theorem aggregate_cost {C : ℝ} (hβ : 0 < β)
    (h : ∀ᶠ n in atTop, N n + 1 ≤ (n+2)^d)
    (hk : ∀ᶠ n in atTop, (K n : ℝ) * block β n ≤ C*n) :
    Tendsto (fun n ↦ K n * priceAt n (N n) / n) atTop (𝓝 0) := by
  have hu := (negligible hβ h).const_mul (2*C)
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (price_nn _ _)) (Nat.cast_nonneg _)) ?_ hu
  filter_upwards [hk,large_block hβ,eventually_gt_atTop 0] with n hn hb h₁
  have h₀ : 0 < (n:ℝ) := by positivity
  have ht := calc
    (K n : ℝ)*((n:ℝ)^β) ≤ K n*(2*(block β n:ℝ)) :=
      mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg _)
    _ ≤ 2*C*n := by linarith only [hn]
  rw [← mul_div_assoc,div_le_div_iff₀ h₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht (price_nn n (N n))]

theorem carried {v : ℕ → ℝ} {C : ℝ} (hβ : 0 < β)
    (hv : Tendsto (fun n ↦ v n / block β n) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, (K n : ℝ) * block β n ≤ C*n) :
    Tendsto (fun n ↦ K n * v n / n) atTop (𝓝 0) := by
  have hu := hv.abs.const_mul C
  rw [abs_zero,mul_zero] at hu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hu
  filter_upwards [hk,large_block hβ,eventually_gt_atTop 0] with n hn hb h₁
  have h₀ : 0 < (n:ℝ) := by positivity
  rw [abs_div,abs_mul,Nat.abs_cast,Nat.abs_cast,abs_div,Nat.abs_cast,← mul_div_assoc,
    div_le_div_iff₀ h₀ hb.1]
  linarith only [mul_le_mul_of_nonneg_right hn (abs_nonneg (v n))]

end Rates

end Angular
end
