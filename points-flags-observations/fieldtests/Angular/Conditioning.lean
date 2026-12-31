import Angular.Weights

/-! # An exponential comparison under finer conditioning -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Angular
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe Readings
open scoped Matrix.Norms.Operator

section Posterior

variable {Ω V U W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSingletonClass V] [MeasurableSingletonClass U] [MeasurableSingletonClass W]
    [Countable V] [Countable U] [Countable W]
    {R : Ω → V} {Y : Ω → U} {Z : Ω → W} {x : Ω} {ρ : Measure Ω}

variable {D T : Type*} [MeasurableSpace D] [MeasurableSpace T]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → D} {h : Ω → T} {f : T → D}
    {a : ℝ≥0∞}

variable [StandardBorelSpace Ω] [Nonempty Ω]

def post (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → T) (x : Ω) :=
  source μ h (h x)

instance (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → T) (x : Ω) :
    IsProbabilityMeasure (post μ h x) := by unfold post; infer_instance

/-- An arbitrary forecast made on less data is unlikely to beat
the sampled finer probability on the same outcome by a large factor. -/
theorem prefix_compare (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hh : Measurable h) (hf : Measurable f) (hr : Measurable R) (hy : Measurable Y)
    (a : ℝ≥0∞) :
    μ {x | cell (post μ h x) (pair R Y) (pair R Y x) <
      a * bid (post μ h x) (post μ (f ∘ h) x) R Y (pair R Y x)} ≤ a := by
  let κ := source μ h
  let ξ := source μ (f ∘ h)
  let E := {b : T × Ω | cell (κ b.1) (pair R Y) (pair R Y b.2) <
    a * bid (κ b.1) (ξ (f b.1)) R Y (pair R Y b.2)}
  have hm : MeasurableSet E := measurableSet_lt
    (measurable_sample κ (pair_m hr hy) measurable_fst ((pair_m hr hy).comp measurable_snd))
    (measurable_const.mul (measurable_bid κ ξ hf hr hy))
  have hu : (μ.map h ⊗ₘ κ) E ≤ a := by
    rw [Measure.compProd_apply hm]
    have hl (t : T) : κ t (Prod.mk t ⁻¹' E) ≤ a := compare (κ t) (ξ (f t)) hr hy a
    haveI : IsProbabilityMeasure (μ.map h) := Measure.isProbabilityMeasure_map hh.aemeasurable
    simpa only [lintegral_const,measure_univ,mul_one] using
      (lintegral_mono (μ := μ.map h) hl)
  rw [show κ = condDistrib id h μ from rfl,compProd_map_condDistrib measurable_id.aemeasurable,
    Measure.map_apply (hh.prodMk measurable_id) hm] at hu
  exact hu

theorem post_positive (μ : Measure Ω) [IsProbabilityMeasure μ] (hh : Measurable h)
    (hy : Measurable Y) : ∀ᵐ x ∂μ, cell (post μ h x) Y (Y x) ≠ 0 := by
  let κ := source μ h
  let E := {b : T × Ω | cell (κ b.1) Y (Y b.2) = 0}
  have hm : MeasurableSet E := measurableSet_eq_fun
    (measurable_sample κ hy measurable_fst (hy.comp measurable_snd)) measurable_const
  have hn : (μ.map h ⊗ₘ κ) E = 0 := by
    rw [Measure.compProd_apply hm]
    have hl (t : T) : κ t (Prod.mk t ⁻¹' E) = 0 := by
      simpa only [ae_iff,not_not] using positive (κ t) Y
    simp only [hl,lintegral_zero]
  rw [show κ = condDistrib id h μ from rfl,compProd_map_condDistrib measurable_id.aemeasurable,
    Measure.map_apply (hh.prodMk measurable_id) hm] at hn
  simpa only [ae_iff,not_not] using hn

end Posterior

section Odds

variable {A B C D : ℝ≥0∞} {t : ℝ}

theorem odds (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0) (hd : D ≠ 0)
    (ha' : A ≠ ∞) (hb' : B ≠ ∞) (hc' : C ≠ ∞) (hd' : D ≠ ∞)
    (h : ENNReal.ofReal (exp (-t)) * (B * (C/D)) ≤ A) :
    -log A.toReal - -log B.toReal ≤ -log C.toReal - -log D.toReal + t := by
  have ha₀ := ENNReal.toReal_pos ha ha'
  have hb₀ := ENNReal.toReal_pos hb hb'
  have hc₀ := ENNReal.toReal_pos hc hc'
  have hd₀ := ENNReal.toReal_pos hd hd'
  have h₀ := ENNReal.toReal_mono ha' h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_div,
    ENNReal.toReal_ofReal (exp_pos _).le] at h₀
  have hp := div_pos hc₀ hd₀
  have hp' := mul_pos hb₀ hp
  have hn := Real.log_le_log (mul_pos (exp_pos _) hp') h₀
  rw [Real.log_mul (exp_pos _).ne' hp'.ne',log_exp,Real.log_mul hb₀.ne' hp.ne',
    Real.log_div hc₀.ne' hd₀.ne'] at hn
  linarith only [hn]

end Odds

section Surprise

variable {Ω V U W : Type*} [MeasurableSpace Ω]
    {R : Ω → V} {Y : Ω → U} {Z : Ω → W} {x : Ω} {ρ σ : Measure Ω} {t : ℝ}

def loss (ρ : Measure Ω) (R : Ω → V) (x : Ω) := -log (cell ρ R (R x)).toReal

def extra (ρ : Measure Ω) (R : Ω → V) (Y : Ω → U) (x : Ω) :=
  loss ρ (pair R Y) x - loss ρ R x

def seen (ρ : Measure Ω) (R : Ω → V) (x : Ω) := cell ρ R (R x) ≠ 0

structure More (ρ σ : Measure Ω) (R : Ω → V) (Y : Ω → U) (t : ℝ) (x : Ω) : Prop where
  old : seen ρ (pair R Y) x
  new : seen σ (pair R Y) x
  compare : extra σ R Y x ≤ extra ρ R Y x + t

lemma small (ρ : Measure Ω) (R : Ω → V) (Y : Ω → U) (x : Ω) :
    cell ρ (pair R Y) (pair R Y x) ≤ cell ρ R (R x) :=
  measure_mono fun _ h ↦ congrArg Prod.fst h

lemma seen.coarse (h : seen ρ (pair R Y) x) : seen ρ R x :=
  (lt_of_lt_of_le (pos_of_ne_zero h) (small ρ R Y x)).ne'

lemma nonnegative [IsFiniteMeasure ρ] (h : seen ρ (pair R Y) x) : 0 ≤ extra ρ R Y x := by
  apply sub_nonneg.mpr
  apply neg_le_neg
  exact log_le_log (ENNReal.toReal_pos h (measure_ne_top _ _))
    (ENNReal.toReal_mono (measure_ne_top _ _) (small ρ R Y x))

lemma sound [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (ho : seen ρ (pair R Y) x) (hn : seen σ (pair R Y) x)
    (h : ENNReal.ofReal (exp (-t)) * bid σ ρ R Y (pair R Y x) ≤
      cell σ (pair R Y) (pair R Y x)) : More ρ σ R Y t x :=
  ⟨ho,hn,odds hn hn.coarse ho ho.coarse (measure_ne_top _ _) (measure_ne_top _ _)
    (measure_ne_top _ _) (measure_ne_top _ _) h⟩

lemma flip_loss (ρ : Measure Ω) (R : Ω → V) (Y : Ω → U) (x : Ω) :
    loss ρ (pair R Y) x = loss ρ (pair Y R) x := by
  simp only [loss,cell,pair,Prod.mk.injEq,and_comm]

theorem chain (ρ : Measure Ω) (R : Ω → V) (Y : Ω → U) (Z : Ω → W) (x : Ω) :
    extra ρ R Y x + extra ρ (pair R Y) Z x =
      extra ρ R Z x + extra ρ (pair R Z) Y x := by
  have he : loss ρ (pair (pair R Y) Z) x = loss ρ (pair (pair R Z) Y) x := by
    simp only [loss,cell,pair,Prod.mk.injEq,and_assoc,and_left_comm,and_comm]
  unfold extra
  rw [he]
  ring

end Surprise

section More

variable {Ω V U W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSingletonClass V] [MeasurableSingletonClass U] [MeasurableSingletonClass W]
    [Countable V] [Countable U] [Countable W]
    {R : Ω → V} {Y : Ω → U} {Z : Ω → W} {x : Ω} {ρ : Measure Ω}

variable {D T : Type*} [MeasurableSpace D] [MeasurableSpace T]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → D} {h : Ω → T} {f : T → D}
    {a : ℝ≥0∞}

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Comparison for a retained label R and an additional reading Y,
evaluated on the same sample under two nested records. -/
theorem more (μ : Measure Ω) [IsProbabilityMeasure μ] (hh : Measurable h)
    (hf : Measurable f) (hr : Measurable R) (hy : Measurable Y) (t : ℝ) :
    μ {x | ¬More (post μ (f ∘ h) x) (post μ h x) R Y t x} ≤ ENNReal.ofReal (exp (-t)) := by
  refine (measure_mono_ae ?_).trans
    (prefix_compare μ hh hf hr hy (ENNReal.ofReal (exp (-t))))
  filter_upwards [post_positive μ hh (pair_m hr hy),
    post_positive μ (hf.comp hh) (pair_m hr hy)] with x hx h'
  intro hn
  exact lt_of_not_ge fun hs ↦ hn (sound h' hx hs)

theorem nested (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hh : Measurable h) (hf : Measurable f) (he : g = f ∘ h)
    (hr : Measurable R) (hy : Measurable Y) (t : ℝ) :
    μ {x | ¬More (post μ g x) (post μ h x) R Y t x} ≤ ENNReal.ofReal (exp (-t)) :=
  he.symm ▸ more μ hh hf hr hy t

end More

end Angular
end
