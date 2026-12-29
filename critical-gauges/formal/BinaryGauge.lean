import TiedSingularity

/-! Translation of the natural gauge to the base-two convention used
by the paper, without a change to the strict threshold. -/
noncomputable section
open FlagRecovery.Barrier.Passage MeasureTheory Measure Filter Topology Set
open scoped ENNReal
namespace Critical.Selected

def binaryGauge (s c : ℝ) (r : ℝ≥0∞) :=
  r ^ s * ENNReal.ofReal (Real.exp
    (Real.log 2*c*Real.sqrt 2 * wave (-Real.log r.toReal / Real.log 2)))

theorem wave_ratio_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => wave (x/b) / wave x) atTop (𝓝 (Real.sqrt (1/b))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro x hx
  have r : Tendsto (fun n => x n / b / x n) atTop (𝓝 (1/b)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hx.eventually_gt_atTop 0] with n hp
    field_simp
  have a := log_ratio (x := fun n => x n / b) (one_div_pos.mpr hb) hx r
  have d := log_ratio zero_lt_one (Real.tendsto_log_atTop.comp hx) a
  have lim := (r.mul d).sqrt
  rw [mul_one] at lim
  apply lim.congr'
  have ht : Tendsto (fun n => x n / b) atTop atTop := hx.atTop_div_const hb
  filter_upwards [ht.eventually_ge_atTop (Real.exp 1),hx.eventually_gt_atTop (Real.exp 1)]
    with n h₁ h₂
  have pos := (Real.exp_pos _).trans h₂
  have hlog := Real.log_pos ((Real.lt_log_iff_exp_lt pos).mpr h₂)
  simp only [Function.comp_apply]
  rw [wave_large h₁,wave_large h₂.le,← Real.sqrt_mul (by positivity : 0 ≤ x n / b),
    ← Real.sqrt_mul pos.le,← Real.sqrt_div' _ (mul_nonneg pos.le hlog.le)]
  congr 1
  ring

theorem binary_comparison {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {s c h : ℝ} (hs : 0 < s)
    (larger : Real.log 2*c*Real.sqrt 2 * Real.sqrt (1/Real.log 2) < h) :
    (Measure.mkMetric (binaryGauge s c) : Measure E) ≤ Measure.mkMetric (gauge s h) := by
  have b := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have limit := (wave_ratio_limit b).const_mul (Real.log 2*c*Real.sqrt 2)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (limit.eventually (gt_mem_nhds larger))
  let R := max M (Real.exp 1 + 1)
  have pos : (0:ℝ≥0∞) < ENNReal.ofReal (Real.exp (-R)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  apply Measure.mkMetric_mono
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos)] with r hr
  by_cases z : r = 0
  · rw [z,binaryGauge,ENNReal.zero_rpow_of_pos hs,zero_mul]
    exact bot_le
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr.le
  have tr := ENNReal.toReal_pos z fin
  have small := ENNReal.toReal_mono ENNReal.ofReal_ne_top hr.le
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at small
  have large := Real.log_le_log tr small
  rw [Real.log_exp] at large
  let x := -Real.log r.toReal
  have xR : R ≤ x := by unfold x; linarith
  have hx : Real.exp 1 < x := by linarith [(le_max_right M (Real.exp 1+1)).trans xR]
  have xp := (Real.exp_pos _).trans hx
  have lp := Real.log_pos ((Real.lt_log_iff_exp_lt xp).mpr hx)
  have wp : 0 < wave x := by rw [wave_large hx.le]; positivity
  have cut := hM x ((le_max_left _ _).trans xR)
  rw [← mul_div_assoc] at cut
  exact mul_le_mul' (le_refl _) (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr ((div_lt_iff₀ wp).mp cut).le))

/-- a and k are given in bits; the input saving is available at every
admissible natural exponent. The same carrier works for the binary gauge. -/
theorem translate_budget {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {J : Type*} [MeasurableSpace J] {μ : Measure J} {ν : J → Measure E}
    {s a c k : ℝ} (hs : 0 < s) (ha : 0 < a) (hc : 0 < c) (room : c * Real.sqrt a < k)
    (natural : ∀ h : ℝ, 0 < h → h * Real.sqrt (Real.log 2 * a / 2) < Real.log 2 * k →
      ∀ᵐ z ∂μ, ∃ X, MeasurableSet X ∧ ν z Xᶜ = 0 ∧ Measure.mkMetric (gauge s h) X = 0) :
    ∀ᵐ z ∂μ, ∃ X, MeasurableSet X ∧ ν z Xᶜ = 0 ∧
      Measure.mkMetric (binaryGauge s c) X = 0 := by
  have b := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let u := Real.log 2*c*Real.sqrt 2 * Real.sqrt (1/Real.log 2)
  let t := Real.sqrt (Real.log 2*a/2)
  have pt : 0 < t := by unfold t; positivity
  have eq : u*t = Real.log 2 * (c * Real.sqrt a) := by
    unfold u t
    rw [mul_assoc, mul_assoc (Real.log 2 * c),← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity), show 2 * (1/Real.log 2 * (Real.log 2*a/2)) = a
        by field_simp]
    ring
  have gap : u < Real.log 2 * k / t := by
    rw [lt_div_iff₀ pt,eq]
    exact mul_lt_mul_of_pos_left room b
  obtain ⟨h,lo,hi⟩ := exists_between gap
  have pos : 0 < u := by unfold u; positivity
  filter_upwards [natural h (pos.trans lo) ((lt_div_iff₀ pt).mp hi)] with z hz
  obtain ⟨X,m,full,zero⟩ := hz
  exact ⟨X,m,full,le_bot_iff.mp (((binary_comparison hs lo) X).trans zero.le)⟩

end Critical.Selected
