import Increments.Decoder
import Angular.Stationary

/-! # The sampled log gain under an integrated budget -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Forecasts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular

section Loss

variable {Ω A Y U : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
    [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {Q : Ω → U} {i k : ℕ}

open Readings

/-- The total bid is allowed to exceed one on individual histories. -/
theorem compare (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (hq : Measurable Q) {w : U → Y → ℝ≥0∞} (hw : ∀ u, Measurable (w u))
    (b : ℝ≥0∞) :
    μ {x | Angular.cell (post μ v x) Q (Q x) < b * w (Q x) (v x)} ≤
      b * ∑' u, ∫⁻ x, w u (v x) ∂μ := by
  let κ := source μ v
  let E := {z : Y × Ω | Angular.cell (κ z.1) Q (Q z.2) < b * w (Q z.2) z.1}
  have hme : MeasurableSet E := by
    have he : Measurable (fun t : Y × U ↦ w t.2 t.1) :=
      measurable_from_prod_countable_left hw
    exact measurableSet_lt
      (measurable_sample κ hq measurable_fst (hq.comp measurable_snd))
      (measurable_const.mul (he.comp (measurable_fst.prodMk (hq.comp measurable_snd))))
  have hl (y : Y) : κ y (Prod.mk y ⁻¹' E) ≤ b * ∑' u, w u y := by
    simpa only [E,preimage_setOf_eq,Readings.price,Readings.fibre,univ_inter,Angular.cell,mem_univ,true_and] using
      overcharge (κ y) Q univ (fun u ↦ w u y) b
  have huge : (μ.map v ⊗ₘ κ) E ≤ b * ∑' u, ∫⁻ x, w u (v x) ∂μ := by
    rw [Measure.compProd_apply hme]
    refine (lintegral_mono (μ := μ.map v) hl).trans_eq ?_
    rw [lintegral_const_mul _ (Measurable.ennreal_tsum hw),
      lintegral_tsum (fun u ↦ (hw u).aemeasurable)]
    congr 1
    exact tsum_congr fun u ↦ lintegral_map (hw u) hv
  rw [show κ = condDistrib id v μ from rfl, compProd_map_condDistrib measurable_id.aemeasurable,
    Measure.map_apply (hv.prodMk measurable_id) hme] at huge
  exact huge

end Loss

section Gain

variable {Ω A Y U : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
    [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {Q : Ω → U} {i k : ℕ}

variable {Y' : Type*} [MeasurableSpace Y'] {h : Ω → Y'} {f : Y' → Y}

omit [MeasurableSpace Ω] [Nonempty Ω] [StandardBorelSpace Ω] [Countable U]
    [MeasurableSpace U] [MeasurableSingletonClass U] in
lemma rewrite_cell {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (Q : Ω → U) (x : Ω) (h : seen ρ Q x) :
    mass (-loss ρ Q x) = cell ρ Q (Q x) := by
  have ht : cell ρ Q (Q x) ≠ ∞ := measure_ne_top _ _
  rw [mass,loss,neg_neg,exp_log (ENNReal.toReal_pos h ht),ENNReal.ofReal_toReal ht]

section
omit [MeasurableSpace Ω] [Nonempty Ω] [StandardBorelSpace Ω] [Countable U]
    [MeasurableSpace U] [MeasurableSingletonClass U]

lemma log_gain {Ω : Type*} [MeasurableSpace Ω] {ρ σ : Measure Ω}
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ] {Q : Ω → U} {x : Ω} {G t : ℝ}
    (h : seen ρ Q x) (k : seen σ Q x)
    (he : mass (-t) * (cell ρ Q (Q x) * mass G) ≤ cell σ Q (Q x)) :
    G - t ≤ loss ρ Q x - loss σ Q x := by
  rw [← rewrite_cell _ _ _ h,← rewrite_cell _ _ _ k,mass_mul,mass_mul] at he
  have hh := ENNReal.toReal_mono (by simp [mass]) he
  simp only [mass,ENNReal.toReal_ofReal (exp_pos _).le,exp_le_exp] at hh
  linarith only [hh]
end

/-- For every fixed outcome the score needs to be fair only after weighting
by the initial price of that outcome. -/
theorem trial (μ : Measure Ω) [IsProbabilityMeasure μ] (hh : Measurable h) (hf : Measurable f)
    (hq : Measurable Q) {G : U → Y' → ℝ} (hg : ∀ u, Measurable (G u))
    (hb : ∀ u, (∫⁻ x, cell (post μ (f ∘ h) x) Q u * mass (G u (h x)) ∂μ)
      ≤ ∫⁻ x, cell (post μ (f ∘ h) x) Q u ∂μ) (t : ℝ) :
    μ {x | ¬ (G (Q x) (h x) - t ≤
        loss (post μ (f ∘ h) x) Q x - loss (post μ h x) Q x)} ≤ mass (-t) := by
  let κ := Readings.source μ (f ∘ h)
  let w (u : U) (y : Y') := cell (κ (f y)) Q u * mass (G u y)
  have hw (u : U) : Measurable (w u) :=
    (measurable_sample κ hq hf measurable_const).mul (hg u).exp.ennreal_ofReal
  have hw₀ (u : U) : Measurable fun x ↦ cell (post μ (f ∘ h) x) Q u :=
    measurable_sample κ hq (hf.comp hh) measurable_const
  have hpay : (∑' u, ∫⁻ x, w u (h x) ∂μ) ≤ 1 := by
    refine (ENNReal.tsum_le_tsum hb).trans_eq ?_
    rw [← lintegral_tsum (fun u ↦ (hw₀ u).aemeasurable)]
    simp_rw [fun x ↦ cellwise (post μ (f ∘ h) x) hq]
    simp
  refine (measure_mono_ae ?_).trans ((compare μ hh hq hw (mass (-t))).trans
    ((mul_le_mul_right hpay _).trans_eq (mul_one _)))
  filter_upwards [post_positive μ (hf.comp hh) hq,post_positive μ hh hq] with x hx hy
  intro hbad
  exact lt_of_not_ge fun hgood ↦ hbad (log_gain hx hy hgood)

end Gain

section Odds

variable {Ω U : Type*} [MeasurableSpace Ω]
  {ρ σ : Measure Ω} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
  {Q : Ω → U} {t s : ℝ} {x : Ω}

lemma ratio (r s : ℝ) : mass r / mass s = mass (r-s) := by
  rw [mass,mass,mass,exp_sub,ENNReal.ofReal_div_of_pos (exp_pos s)]

lemma ratio_gain (h₀ : seen ρ Q x) (h₁ : seen σ Q x)
    (h : ¬loss ρ Q x - loss σ Q x ≤ s+t) :
    mass t ≤ mass (-s) * (cell σ Q (Q x) / cell ρ Q (Q x)) := by
  rw [← rewrite_cell _ _ _ h₀,← rewrite_cell _ _ _ h₁,ratio,mass_mul]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith only [not_le.mp h]))

lemma threshold {μ : Measure Ω} {F : Ω → ℝ≥0∞} (hf : Measurable F) (t : ℝ) :
    μ {x | mass t ≤ F x} ≤ mass (-t) * ∫⁻ x, F x ∂μ := by
  have h := mul_le_mul_right (mul_meas_ge_le_lintegral (μ := μ) hf (mass t)) (mass (-t))
  rwa [← mul_assoc,mass_mul,neg_add_cancel,show mass 0 = 1 by simp [mass],one_mul] at h

end Odds

end Forecasts
end
