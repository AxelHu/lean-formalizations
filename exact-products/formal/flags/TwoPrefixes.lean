import FreshSuffix

/-!
Assign an arbitrary representative to each attainable reading cell
at each depth. The first and second experiments use the same two
reference measures for all representatives at that depth.
-/

noncomputable section
namespace FlagRecovery.Cover
open MeasureTheory Set Filter Real
open scoped ENNReal

variable {U V Ω I : Type*} [MeasurableSpace U] [MeasurableSpace V]
  [MeasurableSpace Ω] [Countable I] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem weights {ρ : Measure U} [IsProbabilityMeasure ρ]
    {S : I → Set U} {c : ℝ≥0∞}
    (meas : ∀ i, MeasurableSet (S i))
    (overlap : ∀ᵐ u ∂ρ, Test.multiplicity S u ≤ c) :
    ∑' i, c⁻¹ * ρ (S i) ≤ 1 := by
  rw [ENNReal.tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (Test.bounded_overlap meas overlap) (zero_le _)).trans
    (ENNReal.inv_mul_le_one c)

theorem cells {A : ℕ → I → Set Ω} (meas : ∀ n i, MeasurableSet (A n i))
    {w : ℕ → I → ℝ≥0∞} (mass : ∀ n, ∑' i, w n i ≤ 1) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, x ∈ A n i →
      0 < w n i → w n i < ENNReal.ofReal (exp (ε * n)) * μ (A n i) := by
  let L (n : ℕ) (i : I) := (A n i).indicator (fun _ => (μ (A n i))⁻¹)
  have hm (n i) : Measurable (L n i) := measurable_const.indicator (meas n i)
  have fair (n i) : (∫⁻ x, L n i x ∂μ) ≤ 1 := by
    unfold L
    rw [lintegral_indicator_const (meas n i)]
    exact ENNReal.inv_mul_le_one _
  filter_upwards [Test.all_labels hm fair ENNReal.one_ne_top mass] with x h
  intro ε hε
  filter_upwards [h ε hε] with n hn
  intro i hi pos
  have p := hn i
  unfold L at p
  rw [indicator_of_mem hi, ← div_eq_mul_inv] at p
  exact (ENNReal.div_lt_iff (Or.inr pos.ne') (Or.inl (measure_ne_top _ _))).mp p

/-- Cell probability is controlled at all large depths for every
successful reading, including a label selected after seeing the path. -/
theorem two_prefixes (ρ : ℕ → Measure U) (τ : ℕ → Measure V)
    [∀ n, IsProbabilityMeasure (ρ n)] [∀ n, IsProbabilityMeasure (τ n)]
    {c : ℕ → ℝ≥0∞} (finite : ∀ n, c n ≠ ∞) (pos : ∀ n, c n ≠ 0)
    {A : ℕ → I → Set Ω} {S : ℕ → I → Set (U × V)}
    (ma : ∀ n i, MeasurableSet (A n i)) (ms : ∀ n i, MeasurableSet (S n i))
    (overlap : ∀ n, ∀ᵐ u ∂(ρ n).prod (τ n), Test.multiplicity (S n) u ≤ c n) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, x ∈ A n i →
      ∀ r t, 0 < r * t → Matched (ρ n) (τ n) (S n i) r t →
        r * t < c n * (ENNReal.ofReal (exp (ε * n)) * μ (A n i)) := by
  have h := cells (μ := μ) ma (fun n => weights (ms n) (overlap n))
  filter_upwards [h] with x hx
  intro ε hε
  filter_upwards [hx ε hε] with n hn
  intro i hi r t rt succ
  have hit := succ.pass (ms n i)
  have hp := ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr (finite n), rt.trans_le hit⟩
  have u := hn i hi hp
  refine hit.trans_lt ?_
  by_contra! neg
  have v := mul_le_mul_of_nonneg_left neg (zero_le (c n)⁻¹)
  rw [← mul_assoc, ENNReal.inv_mul_cancel (pos n) (finite n),one_mul] at v
  exact u.not_ge v

end FlagRecovery.Cover
