import Likelihood.Information
import Directions.Equilibrium

/-! # Exact addition of likelihoods for invertible updates -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Likelihood
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u

section Equality

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {f : Ω → ℝ}
    {x : Ω} {n : ℕ}

variable [IsProbabilityMeasure μ]

theorem rigidity (hf : Measurable f) (hi : Integrable f μ)
    (he : ∫⁻ x, size (f x) ∂μ ≤ 1) :
    (∫ x, f x ∂μ) ≤ 0 ∧ ((∫ x, f x ∂μ) = 0 ↔ f =ᵐ[μ] 0) := by
  obtain ⟨hi',hh⟩ := LocalTest.Masked.Directions.exp_unit hf he
  let g := fun x ↦ exp (f x) - (f x + 1)
  have hg : 0 ≤ g := fun x ↦ sub_nonneg.mpr (Real.add_one_le_exp (f x))
  have hu : Integrable g μ := hi'.sub (hi.add (integrable_const _))
  have h₀ := integral_nonneg (μ := μ) hg
  have h₁ : (∫ x, g x ∂μ) = (∫ x, exp (f x) ∂μ) - ((∫ x, f x ∂μ) + 1) := by
    unfold g
    have hv : Integrable (fun x ↦ f x + 1) μ := hi.add (integrable_const _)
    rw [integral_sub hi' hv,integral_add hi (integrable_const _),
      integral_const,probReal_univ,one_smul]
  refine ⟨by linarith,fun hz ↦ ?_,fun hx ↦ ?_⟩
  · have ha := (integral_eq_zero_iff_of_nonneg hg hu).mp (by linarith)
    filter_upwards [ha] with x hx
    change exp (f x) - (f x + 1) = 0 at hx
    change f x = 0
    exact Classical.byContradiction fun hne ↦ (Real.add_one_lt_exp hne).ne (sub_eq_zero.mp hx).symm
  rw [integral_congr_ae hx]
  exact integral_zero _ _

end Equality

section Identity

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {m : ℕ}

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] [StandardBorelSpace M]
    {m₀ : A → M}

lemma full_cost (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hm : Measurable m₀) (n : ℕ) :
    klDiv ((iid p).map (pair v n)) (prior p v n) =
      n • excess (iid p) (marks m₀) first v := by
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) hv.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := iid p)
    ((measurable_takeWord n).prodMk hv).aemeasurable
  have hs : MeasurableEmbedding (Prod.swap : (Fin n → A) × Y → _) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have hc := couple_cost hL hv hm he n
  unfold coupling at hc
  rw [← embed_kl hs,Measure.prod_swap,Measure.map_map measurable_swap
    ((measurable_takeWord n).prodMk hv)] at hc
  exact hc

end Identity

section Cocycle

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {m : ℕ}
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] [StandardBorelSpace M]
    {m₀ : A → M}

/-- Exact multiplicativity follows from equality of the expected costs.
No product of kernel versions is used. -/
theorem cocycle (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal s) (hs : 0 ≤ s) :
    ∀ᵐ w ∂iid p, ∀ n, logRatio p v n w = score (tailSeq 1) (logStep p v) n w := by
  rw [ae_all_iff]
  intro n
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) hv.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) (pair_m hv n).aemeasurable
  haveI : IsProbabilityMeasure (prior p v n) := by unfold prior; infer_instance
  have hc := full_cost hL hv he hm n
  rw [hi] at hc
  have hf : klDiv ((iid p).map (pair v n)) (prior p v n) ≠ ∞ := by
    rw [hc,nsmul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  obtain ⟨ha,ha'⟩ := klDiv_ne_top_iff.mp hf
  have hi' : Integrable (logRatio p v n) (iid p) := ha'.comp_measurable (pair_m hv n)
  have he' : (∫ w, logRatio p v n w ∂iid p) = n * s := by
    have h := congrArg ENNReal.toReal hc
    rw [toReal_klDiv_of_measure_eq ha (by simp),ENNReal.toReal_nsmul,ENNReal.toReal_ofReal hs,
      nsmul_eq_mul,integral_map (pair_m hv n).aemeasurable ha'.aestronglyMeasurable] at h
    exact h
  obtain ⟨h₁,h₂,h₃⟩ := cost hv hm hi hs
  obtain ⟨h₄,h₅⟩ := expected (f := logStep p v) (ergodic p).toMeasurePreserving
    ((one_m p v).comp (read_m hv)) h₂ n
  rw [h₃] at h₅
  let a := fun w ↦ logRatio p v n w - score (tailSeq 1) (logStep p v) n w
  have hm' : Measurable a := (ratio_m p hv n).sub (score_m p hv n)
  have hmU : Measurable (fun t : A × Y ↦ L t.1 • t.2) :=
    (hL.comp measurable_fst).smul measurable_snd
  have ht := test_log hv hmU he h₁ n
  have hz : (∫ w, a w ∂iid p) = 0 := by
    unfold a
    rw [integral_sub hi' h₄,he',h₅,sub_self]
  filter_upwards [(rigidity hm' (hi'.sub h₄) ht).2.mp hz] with w hw
  exact sub_eq_zero.mp hw

end Cocycle

section InformationLimit

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {m : ℕ}
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] [StandardBorelSpace M]
    {m₀ : A → M}

/-- Invertibility upgrades the one-sided estimate to convergence. -/
theorem information_limit (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal s) (hs : 0 ≤ s) :
    ∀ᵐ w ∂iid p, Tendsto (fun n ↦ logRatio p v n w / n) atTop (𝓝 s) := by
  obtain ⟨_,hh,he'⟩ := cost hv hm hi hs
  have ht := limit (f := logStep p v) (ergodic p) ((one_m p v).comp (read_m hv)) hh
  rw [he'] at ht
  filter_upwards [cocycle hL hv he hm hi hs,ht] with w hw hg
  simpa only [hw] using hg

end InformationLimit

end Likelihood
end
