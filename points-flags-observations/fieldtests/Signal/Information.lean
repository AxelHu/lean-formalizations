import Signal.Predictor
import Signal.Separation

/-! # An unseen coordinate predicts the first letter -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Signal
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions

section Prediction

variable {Ω Y A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [StandardBorelSpace A] [Nonempty A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}

variable {Z : Ω → ℝ}

/-- The refined state inherits freshness by forgetting the scalar. -/
def refineRecord (D : Record μ v T a) (hz : Measurable Z)
    {F : (Y × A) × ℝ → ℝ} (hF : Measurable F)
    (he : ∀ᵐ x ∂μ, Z x = F ((v (T x),a x),Z (T x))) : Step μ v Z T a where
  hv := D.observable
  hg := hz
  ha := D.letter
  hT := D.shift
  fresh := by
    obtain ⟨Q,hQ,_,hq⟩ := D.fresh
    refine ⟨Q.comap Prod.fst measurable_fst, inferInstance, D.observable.prodMk hz, ?_⟩
    exact hq
  push := fun z ↦ (D.push (z.1.1,z.2),F ((z.1.1,z.2),z.1.2))
  push_measurable := by
    have h := D.map_push
    fun_prop
  forward := by
    filter_upwards [D.forward,he] with x hx hx'
    exact Prod.ext hx hx'
  pull := D.pull
  pull_measurable := D.map_pull
  backward := D.backward

theorem positive (σ : Step μ v Z T a)
    (hc : ∃ G : Y × (ℕ → A) → ℝ, Measurable G ∧ ∀ᵐ x ∂μ, G (v x,tape T a x) = Z x)
    (hnd : ¬∃ d : Y → ℝ, Measurable d ∧ ∀ᵐ x ∂μ, d (v x) = Z x) :
    ∃ W : Witness (posterior μ v a), 0 < ∫ x, W.value ((v x,a x),Z x) ∂μ := by
  have hne : ¬ Sufficient μ v Z a := fun hs ↦ hnd
    (decode_prediction σ.hv (measurable_tape σ.hT σ.ha) _ (σ.independence hs) hc)
  obtain ⟨s,t,hs,h⟩ := discrepancy σ.hv σ.ha σ.hg hne
  obtain ⟨φ,hφ,hb,⟨L,hL,hl⟩,hpos⟩ := detect μ
    ((offset_m (posterior μ v a) hs).comp (σ.hv.prodMk σ.ha))
    σ.hg (fun _ ↦ offset_bound _ _ _) t h
  exact ⟨⟨_,_,L,hL,offset_m _ hs,hφ,offset_bound _ s,hb,hl,centered _ hs⟩,hpos⟩

end Prediction

end Signal
end
