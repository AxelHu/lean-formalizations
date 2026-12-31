import Past.Shift
import Mathlib.Dynamics.Ergodic.Extreme

/-! # The independent two-sided shift and almost everywhere factors -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Past
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Stationary

variable {A : Type u} [MeasurableSpace A]
    {m m' : Measure (Shift A)} {p : Measure A} [IsProbabilityMeasure p]

abbrev pair (p : Measure A) := (iid p).prod (iid p)

lemma insert_preserves (p : Measure A) [IsProbabilityMeasure p] :
    MeasurePreserving insert ((iid p).prod p) (iid p) := by
  have h : MeasurePreserving (fun z : A × (ℕ → A) ↦ prepend z.1 z.2) (p.prod (iid p)) (iid p) :=
    ⟨measurable_prepend,iid_prepend p⟩
  exact h.comp (show MeasurePreserving Prod.swap ((iid p).prod p) (p.prod (iid p)) from
    ⟨measurable_swap,Measure.prod_swap⟩)

lemma preserves (p : Measure A) [IsProbabilityMeasure p] [StandardBorelSpace A] [Nonempty A] :
    MeasurePreserving move (pair p) (pair p) := by
  have h := insert_preserves p
  exact ⟨measurable_walk h.measurable,walk_preserving h.measurable h.map_eq⟩

lemma marginal (hm : MeasurePreserving move m m) :
    MeasurePreserving (tailSeq 1) (m.map Prod.snd) (m.map Prod.snd) := by
  refine ⟨measurable_tailSeq _,?_⟩
  rw [Measure.map_map (measurable_tailSeq _) measurable_snd,
    show (tailSeq 1 ∘ Prod.snd : Shift A → ℕ → A) = Prod.snd ∘ move from rfl,
    ← Measure.map_map measurable_snd hm.measurable,hm.map_eq]

lemma scalar [IsFiniteMeasure m] (hm : MeasurePreserving move m m) (ha : m ≪ pair p) :
    ∃ c : ℝ≥0∞, m.map Prod.snd = c • (pair p).map Prod.snd := by
  have he : (pair p).map Prod.snd = iid p := by
    rw [pair,Measure.map_snd_prod,measure_univ,one_smul]
  have hc := ha.map measurable_snd
  rw [he] at hc ⊢
  exact (Likelihood.ergodic p).eq_smul_of_absolutelyContinuous (marginal hm) hc

end Stationary

section Ergodicity

variable {A : Type u} [MeasurableSpace A]
    {m m' : Measure (Shift A)} {p : Measure A} [IsProbabilityMeasure p]

theorem ergodic (p : Measure A) [IsProbabilityMeasure p] [StandardBorelSpace A] [Nonempty A] :
    Ergodic move (pair p) := by
  have h := preserves p
  refine ⟨h,⟨fun S hs hi ↦ ?_⟩⟩
  have hr := h.restrict_preimage hs
  rw [hi] at hr
  obtain ⟨c,hc⟩ := scalar hr (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have ht : MeasurePreserving move (c • pair p) (c • pair p) :=
    ⟨h.measurable,by rw [Measure.map_smul,h.map_eq]⟩
  have he := unique hr ht (by rw [Measure.map_smul,hc])
  rw [eventuallyConst_set',ae_eq_empty,ae_eq_univ]
  have hh := congrArg (fun a : Measure (Shift A) ↦ a Sᶜ) he
  simp only [Measure.restrict_apply hs.compl,compl_inter_self,measure_empty,
    Measure.smul_apply,smul_eq_mul] at hh
  rcases mul_eq_zero.mp hh.symm with h₀|h₀
  · left
    rw [h₀,zero_smul] at he
    simpa using congrArg (fun a : Measure (Shift A) ↦ a univ) he
  exact Or.inr h₀

end Ergodicity

section Factor

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {ν : Measure Y} {T : Ω → Ω} {S : Y → Y} {F : Ω → Y}

theorem factor (he : Ergodic T μ) (hf : MeasurePreserving F μ ν)
    (hs : Measurable S) (h : ∀ᵐ x ∂μ, F (T x) = S (F x)) : Ergodic S ν := by
  refine ⟨⟨hs,?_⟩,⟨fun U hu hij ↦ ?_⟩⟩
  · rw [← hf.map_eq,Measure.map_map hs hf.measurable,
      Measure.map_congr (show S ∘ F =ᵐ[μ] F ∘ T from h.mono fun _ hx ↦ hx.symm),
      ← Measure.map_map hf.measurable he.measurable,he.map_eq]
  have hi : T ⁻¹' (F ⁻¹' U) =ᵐ[μ] F ⁻¹' U := by
    filter_upwards [h] with x hx
    apply propext
    change F (T x) ∈ U ↔ F x ∈ U
    rw [hx]
    exact show F x ∈ S ⁻¹' U ↔ F x ∈ U from by rw [hij]
  have hm := he.quasiErgodic.aeconst_set₀ (hf.measurable hu).nullMeasurableSet hi
  rw [eventuallyConst_set',ae_eq_empty,ae_eq_univ,← preimage_compl,
    hf.measure_preimage hu.nullMeasurableSet,hf.measure_preimage hu.compl.nullMeasurableSet] at hm
  rwa [eventuallyConst_set',ae_eq_empty,ae_eq_univ]

end Factor

end Past
end
