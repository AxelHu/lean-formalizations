import MeshCounts.Lists

/-! # Counting lists fibre by fibre -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace MeshCounts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular
open Forecasts

section Section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {B : Set Ω} {x : Ω} {t : ℝ}

theorem on_fibre (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v) :
    ∀ᵐ y ∂μ.map v, ∀ᵐ x ∂Readings.source μ v y, v x = y := by
  letI := upgradeStandardBorel Y
  apply Measure.ae_ae_of_ae_compProd (p := fun z : Y × Ω ↦ v z.2 = z.1)
  rw [show Readings.source μ v = condDistrib id v μ from rfl,
    compProd_map_condDistrib measurable_id.aemeasurable]
  exact (ae_map_iff (hv.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hv.comp measurable_snd) measurable_fst)).mpr
      (ae_of_all _ fun _ ↦ rfl)

/-- The retained event is measurable. The fibre arguments establishing
a bound on it need not be selected in a measurable manner. -/
theorem lift (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    {E : Set (Y × Ω)} (he : MeasurableSet E) {a : ℝ≥0∞}
    (h : ∀ y, Readings.source μ v y {x | v x = y ∧ (y,x) ∈ E} ≤ a) :
    μ {x | (v x,x) ∈ E} ≤ a := by
  let κ := Readings.source μ v
  have hb : (μ.map v ⊗ₘ κ) E ≤ a := by
    rw [Measure.compProd_apply he]
    haveI : IsProbabilityMeasure (μ.map v) := Measure.isProbabilityMeasure_map hv.aemeasurable
    have h₁ : ∀ᵐ y ∂μ.map v, κ y (Prod.mk y ⁻¹' E) ≤ a := by
      filter_upwards [on_fibre μ hv] with y hy
      refine le_trans (measure_mono_ae ?_) (h y)
      filter_upwards [hy] with x hx
      exact fun ht ↦ ⟨hx,ht⟩
    simpa only [lintegral_const,measure_univ,mul_one] using lintegral_mono_ae h₁
  rw [show κ = condDistrib id v μ from rfl,
    compProd_map_condDistrib measurable_id.aemeasurable,Measure.map_apply
      (hv.prodMk measurable_id) he] at hb
  exact hb

end Section

section Bound

variable {Ω U V W Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V] [MeasurableSingletonClass W]
    [Countable U] [Countable V] [Countable W]
    {Q : Ω → U} {R : Ω → V} {S : Ω → W} {ρ : Measure Ω}
    {B : Set Ω} {x : Ω} {t c : ℝ}
variable [MeasurableSpace Y] [StandardBorelSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y}

def On (B : Set Ω) (v : Ω → Y) (R : Ω → V) (Q : Ω → U) (c : ℝ) :=
  ∀ y : Y, Choices ({x | v x = y} ∩ B) R Q c

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y] in
lemma loss_m (κ : Kernel Y Ω) (hr : Measurable R) :
    Measurable fun p : Y × Ω ↦ loss (κ p.1) R p.2 :=
  (measurable_sample κ hr measurable_fst (hr.comp measurable_snd)).ennreal_toReal.log.neg

theorem bound (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (hB : MeasurableSet B) (hr : Measurable R) (hq : Measurable Q)
    (h : On B v R Q c) (t : ℝ) :
    μ {x | x ∈ B ∧ ¬extra (post μ v x) R Q x ≤ c+t} ≤ mass (-t) := by
  let κ := Readings.source μ v
  let E := {p : Y × Ω | p.2 ∈ B ∧ ¬extra (κ p.1) R Q p.2 ≤ c+t}
  have he : MeasurableSet E := (hB.preimage measurable_snd).inter
    (measurableSet_le ((loss_m κ (pair_m hr hq)).sub (loss_m κ hr)) measurable_const).compl
  refine lift μ hv he fun y ↦ le_trans (measure_mono ?_) (spent (ρ := κ y) hr (h y) t)
  rintro x ⟨hx,hb,hp⟩
  exact ⟨⟨hx,hb⟩,hp⟩

def One (B : Set Ω) (v : Ω → Y) (Q : Ω → U) (c : ℝ) :=
  ∀ y : Y, ∃ s : Finset U, (s.card:ℝ) ≤ exp c ∧ ∀ x ∈ B, v x = y → Q x ∈ s

omit [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
    [MeasurableSpace Y] [StandardBorelSpace Y] [StandardBorelSpace Ω] [Nonempty Ω] in
lemma singleton [IsProbabilityMeasure ρ] (Q : Ω → U) (x : Ω) :
    extra ρ (fun _ ↦ ()) Q x = loss ρ Q x := by
  simp [extra,loss,cell,pair]

theorem one (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (hB : MeasurableSet B) (hq : Measurable Q) (h : One B v Q c) (t : ℝ) :
    μ {x | x ∈ B ∧ ¬loss (post μ v x) Q x ≤ c+t} ≤ mass (-t) := by
  have ho : On B v (fun _ ↦ ()) Q c := by
    intro y _
    obtain ⟨s,hs,he⟩ := h y
    exact ⟨s,hs,fun x hx _ ↦ he x hx.2 hx.1⟩
  simpa only [singleton] using bound μ hv hB measurable_const hq ho t

end Bound

end MeshCounts
end
