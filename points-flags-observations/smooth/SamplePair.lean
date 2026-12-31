import ExpectedMass

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

namespace Depth
variable (W : Depth)

theorem surprise {d b : ℝ} {mass : ℕ → ℝ}
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      Real.exp (-W.target d b m - ε * m) ≤ mass m)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      mass m ≤ Real.exp (-W.target d b m + ε * m)) :
    Tendsto (fun m => (-Real.log (mass m) - (b * m + (d-b) * W.cut m)) / m)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hl (ε/2) (by positivity), hu (ε/2) (by positivity),
    eventually_gt_atTop 0] with m hlo hhi hm
  have hm' : 0 < (m : ℝ) := by positivity
  have hp := (Real.exp_pos _).trans_le hlo
  have h₁ := (Real.le_log_iff_exp_le hp).mpr hlo
  have h₂ := (Real.log_le_iff_le_exp hp).mpr hhi
  unfold target at h₁ h₂
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hm', div_lt_iff₀ hm', abs_lt]
  constructor <;> linarith [mul_pos he hm']

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℝ}

theorem full_mass_bound {a b d : ℝ} (ha : 0 ≤ a) (hb : b < d)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        d - ε - b ≤ a * (W.w (j+1) - W.w j))
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) μ)
    (hp : ∀ n x, 0 ≤ f n x)
    (h : ∀ ε : ℝ, 0 < ε → ε < d - b → ∀ᶠ m in atTop,
        (∫ x, f m x ∂μ) ≤ Real.exp (ε * m) * W.bill (d-ε) b a m) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
        f m x ≤ Real.exp (-W.target d b m + ε * m) := by
  let δ (k : ℕ) := (d - b) * (1 / (k + 1 : ℝ))
  have hd := sub_pos.mpr hb
  have ht : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (d-b)
  have hh : ∀ᵐ x ∂μ, ∀ k : ℕ, δ k < d - b → ∀ᶠ m in atTop,
      f m x ≤ Real.exp (-W.target d b m + 4 * δ k * m) := by
    apply ae_all_iff.mpr
    intro k
    by_cases hk : δ k < d - b
    · have he : 0 < δ k := by unfold δ; positivity
      filter_upwards [W.ae_mass_bound ha he (by linarith : b ≤ d - δ k) (hs _ he)
        hm hi hp (h _ he hk)] with x hx _ using hx
    exact Eventually.of_forall fun _ h' => False.elim (hk h')
  filter_upwards [hh] with x hx ε he
  obtain ⟨k,hk,hk'⟩ := ((ht.eventually (gt_mem_nhds hd)).and
    (ht.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))).exists
  filter_upwards [hx k hk] with m hm'
  refine hm'.trans (Real.exp_le_exp.mpr ?_)
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m))

theorem sample_pair {a b d l u : ℝ} (ha : 0 ≤ a) (hb : b < d)
    (hw : Endpoints W.fraction ((l-b)/(d-b)) ((u-b)/(d-b)))
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        d - ε - b ≤ a * (W.w (j+1) - W.w j))
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) μ)
    (hp : ∀ n x, 0 ≤ f n x)
    (h : ∀ ε : ℝ, 0 < ε → ε < d - b → ∀ᶠ m in atTop,
        (∫ x, f m x ∂μ) ≤ Real.exp (ε * m) * W.bill (d-ε) b a m)
    (hl : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
        Real.exp (-W.target d b m - ε * m) ≤ f m x) :
    ∀ᵐ x ∂μ, liminf (fun m => -Real.log (f m x) / m) atTop = l ∧
      limsup (fun m => -Real.log (f m x) / m) atTop = u := by
  filter_upwards [hl,W.full_mass_bound ha hb hs hm hi hp h] with x hx hx'
  exact W.local_pair (information := fun m => -Real.log (f m x)) hb hw
    (W.surprise (mass := fun m => f m x) hx hx')
end Depth
end FlagRecovery.Smooth
