import Wagers.Infinite

/-! # Approaching every rate below relative entropy -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Wagers
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked

section Dual

variable {E : Type*} [MeasurableSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {b c : ℝ} {f g : E → ℝ}

lemma near_score (h : klDiv μ ν ≠ ∞) (hc : c < (klDiv μ ν).toReal) :
    ∃ (b : ℝ) (f : E → ℝ), 0 ≤ b ∧ Measurable f ∧ (∀ x, |f x| ≤ b) ∧
      c < utility μ ν f := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp h
  rw [toReal_klDiv ha hi] at hc
  simp only [probReal_univ,add_sub_cancel_right] at hc
  have hv := (score_limit ha hi).sub
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  rw [sub_zero] at hv
  obtain ⟨n,hn⟩ := (hv.eventually (lt_mem_nhds hc)).exists
  exact ⟨n,trunc μ ν n,Nat.cast_nonneg _,trunc_m _ _ _,trunc_bound _ _ _,by
    simp only [Function.comp_apply] at hn
    unfold utility
    linarith only [hn,exp_price ha n]⟩

/-- Strict comparison in real units, allowing negative targets and an infinite rate. -/
def Below (c : ℝ) (h : ℝ≥0∞) : Prop := h = ∞ ∨ c < h.toReal

theorem below_score (hc : Below c (klDiv μ ν)) :
    ∃ (b : ℝ) (f : E → ℝ), 0 ≤ b ∧ Measurable f ∧ (∀ x, |f x| ≤ b) ∧
      c < utility μ ν f := by
  by_cases h : klDiv μ ν = ∞
  · exact infinite_score h c
  exact near_score h (hc.resolve_left h)

theorem lipschitz_score {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [(P+Q).WeaklyRegular]
    (hc : Below c (klDiv P Q)) :
    ∃ (b : ℝ) (g : X → ℝ) (n : ℕ), 0 ≤ b ∧ LipschitzWith n g ∧
      (∀ x, |g x| ≤ b) ∧ c < utility P Q g := by
  obtain ⟨b,f,hb,hm,hf,h₀⟩ := below_score hc
  let ε := (utility P Q f - c)/2/(1+exp b)
  have hε : 0 < ε := by unfold ε; exact div_pos (half_pos (sub_pos.mpr h₀)) (by positivity)
  obtain ⟨g,hg,⟨n,hn⟩,h₁⟩ := approximation (μ := P+Q) hm hb hf hε
  have h₂ := close (μ := P) (ν := Q) hm hf hn.continuous.measurable hg
  have h₃ := (le_div_iff₀' (by positivity : 0 < 1+exp b)).mp h₁
  exact ⟨b,g,n,hb,hn,hg,by linarith only [h₀,h₂,h₃]⟩

end Dual

section Score

variable {Y V A : Type*} [MeasurableSpace Y] [MeasurableSpace V] [MeasurableSpace A]
    [MetricSpace V] [BorelSpace V] {K : Kernel Y A} [IsMarkovKernel K]
    {b L : ℝ} {f : (Y × V) × A → ℝ}

/-- Score for a single observation. The Lipschitz bound is uniform in
the current record and the next letter. -/
structure Regular (f : (Y × V) × A → ℝ) (b L : ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ z, |f z| ≤ b
  cost : 0 ≤ b
  rate : 0 ≤ L
  compare : ∀ y v v' a, f ((y,v),a) - f ((y,v'),a) ≤ L * dist v v'

theorem test_score [StandardBorelSpace Y] [StandardBorelSpace A] [SecondCountableTopology V]
    {μ ν : Measure ((Y × V) × A)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc : Below c (klDiv μ ν)) :
    ∃ (g : (Y × V) × A → ℝ) (b L : ℝ), Regular g b L ∧ c < utility μ ν g := by
  letI := upgradeStandardBorel Y
  letI := upgradeStandardBorel A
  letI := TopologicalSpace.metrizableSpaceMetric Y
  letI := TopologicalSpace.metrizableSpaceMetric A
  obtain ⟨b,g,n,hb,hl,hg,hv⟩ := lipschitz_score hc
  refine ⟨g,b,n,⟨hl.continuous.measurable,hg,hb,Nat.cast_nonneg _,?_⟩,hv⟩
  intro y z z' a
  have h₀ := hl.dist_le_mul ((y,z),a) ((y,z'),a)
  simp only [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,
    max_eq_right dist_nonneg,NNReal.coe_natCast] at h₀
  exact (le_abs_self _).trans h₀

end Score

end Wagers
end
