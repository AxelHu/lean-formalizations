import FirstCut.Rates

/-! # Equal coarse laws in a variational estimate -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Directions
open LocalTest.Masked.FirstCut

section Cancel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g u : Ω → ℝ}

private lemma clipped_diff {w a b : ℝ} (h : w ≤ a-b) (z : ℝ) :
    |min w (min a z - min b z)| ≤ |w| := by
  rw [abs_le]
  refine ⟨le_min (neg_abs_le _) ?_,(min_le_left _ _).trans (le_abs_self _)⟩
  rcases le_total a z with ha | ha
  · rw [min_eq_left ha]
    exact ((neg_abs_le w).trans h).trans (sub_le_sub_left (min_le_left b z) a)
  rw [min_eq_right ha]
  exact (neg_nonpos.mpr (abs_nonneg w)).trans (sub_nonneg.mpr (min_le_right b z))

/-- One-sided cancellation for an identically distributed pair. Neither
potential is assumed integrable. No invariance of their joint law is used. -/
theorem cancel (hf : Measurable f) (hg : Measurable g)
    (he : μ.map f = μ.map g) (hp : ∀ x, 0 ≤ f x) (hq : ∀ x, 0 ≤ g x)
    (hi : Integrable u μ) (h : ∀ᵐ x ∂μ, u x ≤ f x - g x) :
    ∫ x, u x ∂μ ≤ 0 := by
  let t (n : ℕ) (x : ℝ) := min x (n:ℝ)
  have hm (n : ℕ) : Measurable (t n) := measurable_id.min measurable_const
  have hint (a : Ω → ℝ) (ha : Measurable a) (hb : ∀ x, 0 ≤ a x) (n : ℕ) :
      Integrable (fun x ↦ t n (a x)) μ := by
    apply (integrable_const (μ := μ) (n:ℝ)).mono' ((hm n).comp ha).aestronglyMeasurable
    filter_upwards with x
    change ‖min (a x) (n:ℝ)‖ ≤ (n:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hb x) (Nat.cast_nonneg _))]
    exact min_le_right _ _
  let F (n : ℕ) (x : Ω) := min (u x) (t n (f x) - t n (g x))
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    hi.aestronglyMeasurable.inf
      (((hm n).comp hf).sub ((hm n).comp hg)).aestronglyMeasurable
  have hd (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖u x‖ := by
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact clipped_diff hx _
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (u x)) := by
    filter_upwards [h] with x hx
    apply Filter.EventuallyEq.tendsto
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g x))] with n hn hn'
    exact show F n x = u x by simp only [F,t,min_eq_left hn,min_eq_left hn',min_eq_left hx]
  refine le_of_tendsto
    (tendsto_integral_of_dominated_convergence (fun x ↦ ‖u x‖) hF hi.norm hd hlim) ?_
  filter_upwards with n
  have hf' := hint f hf hp n
  have hg' := hint g hg hq n
  apply le_trans (integral_mono_ae (hi.mono (hF n) (hd n)) (hf'.sub hg')
    (Filter.Eventually.of_forall fun _ ↦ min_le_right _ _))
  simp only [Pi.sub_apply]
  rw [integral_sub hf' hg',← integral_map hf.aemeasurable (hm n).aestronglyMeasurable,
    ← integral_map hg.aemeasurable (hm n).aestronglyMeasurable,he,sub_self]

end Cancel

section Equilibrium

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g u : Ω → ℝ}

/-- The prior can put mass outside the support of the true experiment. -/
theorem discard_density {w : Ω → ℝ≥0∞} (hac : P ≪ Q)
    (hw : Measurable w) (h : ∀ᵐ x ∂P, mass (u x) ≤ w x) :
    ∫⁻ x, mass (u x - llr P Q x) ∂P ≤ ∫⁻ x, w x ∂Q := by
  calc
    _ ≤ ∫⁻ x, (Q.rnDeriv P) x * w x ∂P := by
      apply lintegral_mono_ae
      filter_upwards [exp_neg_llr hac,Measure.rnDeriv_lt_top Q P,h] with x hx ht hu
      change exp (-llr P Q x) = ((Q.rnDeriv P) x).toReal at hx
      rw [sub_eq_add_neg,add_comm,← mass_mul]
      apply le_trans (mul_le_mul_right hu _)
      unfold mass
      rw [hx,ENNReal.ofReal_toReal ht.ne]
    _ = ∫⁻ x, w x ∂P.withDensity (Q.rnDeriv P) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) hw]
      rfl
    _ ≤ _ := lintegral_mono' (Measure.withDensity_rnDeriv_le _ _) le_rfl

omit [IsProbabilityMeasure P] in
lemma exp_unit (hu : Measurable u) (h : ∫⁻ x, mass (u x) ∂P ≤ 1) :
    Integrable (fun x ↦ exp (u x)) P ∧ (∫ x, exp (u x) ∂P) ≤ 1 := by
  have hm : AEStronglyMeasurable (fun x ↦ exp (u x)) P := hu.exp.aestronglyMeasurable
  have hp : (0 : Ω → ℝ) ≤ᶠ[ae P] (fun x ↦ exp (u x)) :=
    Filter.Eventually.of_forall fun _ ↦ (exp_pos _).le
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm hp).mp (h.trans_lt
    ENNReal.one_lt_top).ne,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hm]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top h).trans_eq ENNReal.toReal_one

/-- A variational information bound with an unbounded coboundary.
The integrable differences are taken only after cancellation. -/
theorem equilibrium (hkl : klDiv P Q ≠ ∞)
    (hf : Measurable f) (hg : Measurable g) (he : P.map f = P.map g)
    (hp : ∀ x, 0 ≤ f x) (hq : ∀ x, 0 ≤ g x)
    (hu : Measurable u) (hi : Integrable u P)
    {w : Ω → ℝ≥0∞} (hw : Measurable w)
    (hle : ∀ᵐ x ∂P, mass (u x + g x - f x) ≤ w x)
    (h : ∫⁻ x, w x ∂Q ≤ 1) :
    ∫ x, u x ∂P ≤ (klDiv P Q).toReal := by
  obtain ⟨ha,hℓ⟩ := klDiv_ne_top_iff.mp hkl
  let θ := fun x ↦ u x + g x - f x - llr P Q x
  have hv := (hu.add hg).sub hf
  obtain ⟨hθ,ht⟩ := exp_unit (hv.sub (measurable_llr P Q)) ((discard_density ha hw hle).trans h)
  let r := fun x ↦ u x - llr P Q x + 1 - exp (θ x)
  have hr : Integrable r P := ((hi.sub hℓ).add (integrable_const _)).sub hθ
  have hb : ∀ᵐ x ∂P, r x ≤ f x - g x := by
    filter_upwards with x
    have hz := add_one_le_exp (θ x)
    dsimp only [r,θ] at hz ⊢
    linarith only [hz]
  have hc := cancel hf hg he hp hq hr hb
  have hu' : Integrable (fun x ↦ u x - llr P Q x) P := hi.sub hℓ
  have hs : Integrable (fun x ↦ u x - llr P Q x + 1) P := hu'.add (integrable_const _)
  change Integrable (fun x ↦ exp (θ x)) P at hθ
  change (∫ x, exp (θ x) ∂P) ≤ 1 at ht
  unfold r at hc
  rw [integral_sub hs hθ,integral_add hu' (integrable_const _),
    integral_sub hi hℓ,integral_const,probReal_univ,one_smul] at hc
  rw [toReal_klDiv_of_measure_eq ha (by simp)]
  linarith only [hc,ht]

end Equilibrium

end LocalTest.Masked.Directions
end
