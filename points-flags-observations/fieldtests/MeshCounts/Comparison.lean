import MeshCounts.Retained

/-! # Direct and indirect comparisons of sampled reports -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace MeshCounts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular
open Forecasts

section Direct

variable {Ω U V W : Type*} [MeasurableSpace Ω]
    {Q : Ω → U} {R : Ω → V} {S : Ω → W} {ρ σ : Measure Ω}
    {x : Ω} {t c : ℝ}

def gain (ρ σ : Measure Ω) (R : Ω → V) (x : Ω) :=
  loss ρ R x - loss σ R x

lemma flip_seen (h : seen ρ (pair R Q) x) : seen ρ (pair Q R) x := by
  simpa only [seen,cell,pair,Prod.mk.injEq,and_comm] using h

theorem direct [IsFiniteMeasure σ] (h : More ρ σ R Q t x) :
    gain ρ σ R x - extra ρ Q R x - t ≤ gain ρ σ Q x := by
  have hn := nonnegative (flip_seen h.new)
  have hc := h.compare
  unfold gain extra at *
  linarith only [hn,hc,flip_loss ρ Q R x,flip_loss σ Q R x]

theorem combine (ρ : Measure Ω) (R : Ω → V) (Q : Ω → U) (S : Ω → W) (x : Ω) :
    extra ρ Q (pair R S) x = extra ρ Q R x + extra ρ (pair Q R) S x := by
  have he : loss ρ (pair Q (pair R S)) x = loss ρ (pair (pair Q R) S) x := by
    simp only [loss,cell,pair,Prod.mk.injEq,and_assoc]
  unfold extra
  rw [he]
  ring

theorem insertion [IsFiniteMeasure σ] (h : More ρ σ (pair R S) Q t x) :
    gain ρ σ R x + movement ρ σ R S x - extra ρ Q R x - extra ρ (pair Q R) S x - t ≤
      gain ρ σ Q x := by
  have he := direct h
  rw [combine] at he
  unfold gain movement extra at *
  linarith only [he]

end Direct

section Sample

variable {Ω U V W Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V] [MeasurableSingletonClass W]
    [Countable U] [Countable V] [Countable W]
    {Q : Ω → U} {R : Ω → V} {S : Ω → W} {ρ : Measure Ω}
    {B : Set Ω} {x : Ω} {t c : ℝ}
variable [MeasurableSpace Y] [StandardBorelSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y}
variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {u : Ω → ℕ → A} {i k : ℕ}

/-- If R can be read from Q and the history, comparison costs only t. -/
theorem sample (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (hu : Measurable u) (hik : i ≤ k) (hr : Measurable R) (hq : Measurable Q)
    (h : ∀ x y, before v u i x = before v u i y → Q x = Q y → R x = R y) (t : ℝ) :
    μ {x | ¬gain (belief μ v u i x) (belief μ v u k x) R x - t ≤
      gain (belief μ v u i x) (belief μ v u k x) Q x} ≤ mass (-t) := by
  refine le_trans (measure_mono_ae ?_) (compare_prefix μ hv hu hik hr hq t)
  filter_upwards [determined μ (before_m hv hu i) h] with x hx
  intro hbad hc
  apply hbad
  simpa only [belief,hx,sub_zero] using direct hc

/-- The surprise of the intermediate label need not be small everywhere. -/
theorem indirect (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (hu : Measurable u) (hik : i ≤ k) (hr : Measurable R) (hq : Measurable Q)
    (hs : Measurable S)
    (h : ∀ x y, before v u i x = before v u i y →
      pair Q R x = pair Q R y → S x = S y) (t : ℝ) :
    μ {x | ¬gain (belief μ v u i x) (belief μ v u k x) (pair R S) x -
      extra (belief μ v u i x) Q R x - t ≤
      gain (belief μ v u i x) (belief μ v u k x) Q x} ≤ mass (-t) := by
  refine le_trans (measure_mono_ae ?_) (compare_prefix μ hv hu hik (pair_m hr hs) hq t)
  filter_upwards [determined μ (before_m hv hu i) h] with x hx
  intro hbad hc
  apply hbad
  simpa only [combine,belief,hx,add_zero] using direct hc

end Sample

end MeshCounts
end
