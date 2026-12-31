import Radial.Prices

/-! # Half the available resolution is enough -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Radial
open LocalTest.Masked.Directions

section Octave

variable {M θ τ γ : ℝ} {d m i : ℕ}

def grow (τ : ℝ) (i : ℕ) := (2:ℝ) ^ (τ*i)

def subdivide (i : ℕ) := ⌈grow (1/2) i⌉₊

def tiny (γ : ℝ) (i : ℕ) := (2:ℝ) ^ (-(γ*i))

lemma grow_pos (τ : ℝ) (i : ℕ) : 0 < grow τ i := by unfold grow; positivity

theorem grow_tendsto (h : 0 < τ) : Tendsto (grow τ) atTop atTop := by
  have h' := (Real.tendsto_exp_atTop.comp
    (Tendsto.const_mul_atTop (mul_pos (Real.log_pos (by norm_num : (1:ℝ)<2)) h)
      (tendsto_natCast_atTop_atTop (R := ℝ))))
  change Tendsto (fun i : ℕ ↦ grow τ i) atTop atTop
  simpa only [grow,Function.comp_def,mul_assoc,Real.rpow_def_of_pos
    (by norm_num : (0:ℝ)<2)] using h'

lemma large_grid : Tendsto subdivide atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro n
  filter_upwards [(grow_tendsto (by norm_num : (0:ℝ)<1/2)).eventually
    (eventually_ge_atTop (n:ℝ))] with i hi
  exact Nat.cast_le.mp (hi.trans (Nat.le_ceil _))

lemma tiny_pos (γ : ℝ) (i : ℕ) : 0 < tiny γ i := by unfold tiny; positivity

theorem tiny_tendsto (h : 0 < γ) : Tendsto (tiny γ) atTop (𝓝 0) := by
  change Tendsto (fun i : ℕ ↦ tiny γ i) atTop (𝓝 0)
  simpa only [tiny,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),grow,Function.comp_def]
    using tendsto_inv_atTop_zero.comp (grow_tendsto h)

theorem low_growth (ht : 0 < θ) (h : τ * (5*d+10) ≤ θ/2) :
    (grow τ i)^(5*d+10) ≤ exp (θ * log (subdivide i)) := by
  have hf := Real.log_le_log (grow_pos (1/2) i) (Nat.le_ceil _)
  unfold grow at *
  rw [Real.log_rpow (by norm_num)] at hf
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow,Real.log_rpow (by norm_num)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hf ht.le)
  push_cast
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hx := mul_le_mul_of_nonneg_right h (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hl.le)
  linarith only [hx]

lemma valid_spacing (ht : 0 < θ) (hu : θ ≤ 1/4)
    (h : τ * (5*d+10) ≤ θ/2) (hx : 4 ≤ grow τ i) :
    (grow τ i)^7 ≤ (subdivide i:ℝ) := by
  have hh := low_growth (i := i) ht h
  apply (pow_le_pow_right₀ (by linarith : 1 ≤ grow τ i)
    (by omega : 7 ≤ 5*d+10)).trans
  apply hh.trans
  have hp : 1 ≤ (subdivide i:ℝ) := le_trans
    (Real.one_le_rpow (by norm_num) (by positivity : 0 ≤ (1:ℝ)/2*i)) (Nat.le_ceil _)
  rw [← Real.le_log_iff_exp_le (zero_lt_one.trans_le hp)]
  exact mul_le_of_le_one_left (Real.log_nonneg hp) (by linarith)

end Octave

section Decay

variable {M θ τ γ r : ℝ} {d m i : ℕ}

def setting (τ γ : ℝ) (i m : ℕ) (M r : ℝ) :=
  tuning (grow τ i) (subdivide i) m M r (tiny γ i)

theorem setting_bounds (ht : 0 < θ) (hu : θ ≤ 1/4) (hm : 0 ≤ M)
    (hτ : 0 < τ) (hγ : γ ≤ τ) (h : τ * (5*d+10) ≤ θ/2) :
    ∀ᶠ i : ℕ in atTop, ∀ (m : ℕ) (r : ℝ), 0 < r →
      (setting τ γ i m M r).Valid ∧
      tiny γ i + (tiny γ i + (setting τ γ i m M r).charge d m θ) ≤ 6 * tiny γ i := by
  filter_upwards [(grow_tendsto hτ).eventually (eventually_ge_atTop 4),
    (grow_tendsto hτ).eventually (eventually_ge_atTop (2*(M*3+1))),
    large_grid.eventually (eventually_gt_atTop 1)] with i hx hl hN
  intro m r hr
  refine ⟨tuning_valid hx (valid_spacing ht hu h hx) hN hm hl hr (tiny_pos γ i).le,?_⟩
  have he : (grow γ i) ≤ (grow τ i)^2 := by
    have hi := mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) i)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hi).trans
      (by change grow τ i ≤ (grow τ i)^2; nlinarith)
  have hf : 4 / (grow τ i)^2 ≤ 4 * tiny γ i := by
    apply le_trans (div_le_div_of_nonneg_left (by norm_num) (grow_pos _ _) he)
    rw [div_eq_mul_inv,tiny,Real.rpow_neg (by norm_num)]
    exact le_rfl
  have hp : (setting τ γ i m M r).charge d m θ ≤ 4 * tiny γ i :=
    (tuned_rate hx hm hl hN (low_growth ht h)).trans hf
  linarith only [hp]

end Decay

end LocalTest.Masked.Radial
end
