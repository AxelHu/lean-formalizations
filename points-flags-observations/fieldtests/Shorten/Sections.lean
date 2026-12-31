import Triangles.Recovery

/-! # Conditional Birkhoff averages on reference sections -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Shorten
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Likelihood Fibres Mesh

section Averages

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} {U : ℕ → Set Ω}

def costOf (E : Set Ω) := E.indicator (fun _ ↦ (1:ℝ))

omit [MeasurableSpace Ω] in
lemma one {E : Set Ω} (x : Ω) : costOf E x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ E <;> simp [costOf,h]

lemma cost_meas {E : Set Ω} (he : MeasurableSet E) : Measurable (costOf E) :=
  measurable_const.indicator he

lemma cost_int {E : Set Ω} (he : MeasurableSet E) : Integrable (costOf E) μ :=
  (integrable_const (1:ℝ)).indicator he

omit [IsProbabilityMeasure μ] in
lemma total {E : Set Ω} (he : MeasurableSet E) :
    (∫ x, costOf E x ∂μ) = μ.real E := by
  rw [costOf,integral_indicator he,setIntegral_const,smul_eq_mul,mul_one]

lemma average_event (ht : Ergodic T μ) {E : Set Ω} (he : MeasurableSet E) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ score T (costOf E) n x / n) atTop (𝓝 (μ.real E)) := by
  have h := Likelihood.limit ht (cost_meas he) (cost_int he)
  rwa [total he] at h

omit [MeasurableSpace Ω] in
lemma range_event (T : Ω → Ω) (E : Set Ω) (x : Ω) (n : ℕ) :
    score T (costOf E) n x / n ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ (one _).1) (Nat.cast_nonneg _)
  have h : score T (costOf E) n x ≤ (n:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum fun _ _ ↦ (one _).2
      _ = _ := by simp
  rcases Nat.eq_zero_or_pos n with h₀|h₀
  · simp [h₀]
  exact (div_le_one (by exact_mod_cast h₀ : (0:ℝ) < n)).mpr h

end Averages

section Conditional

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ξ × Ω → Ξ × Ω} {E : Set (Ξ × Ω)} {x : Ξ}

def chance (μ : Measure Ω) (T : Ξ × Ω → Ξ × Ω) (E : Set (Ξ × Ω)) (x : Ξ) (m : ℕ) :=
  μ.real {w | T^[m] (x,w) ∈ E}

omit [IsProbabilityMeasure μ] in
lemma check_m (ht : Measurable T) (he : MeasurableSet E) (x : Ξ) (m : ℕ) :
    MeasurableSet {w | T^[m] (x,w) ∈ E} :=
  (measurable_const.prodMk measurable_id) (ht.iterate m he)

lemma average_chance (ht : Measurable T) (he : MeasurableSet E) (x : Ξ) (n : ℕ) :
    (∫ w, score T (costOf E) n (x,w) / n ∂μ) =
      (∑ m ∈ Finset.range n, chance μ T E x m) / n := by
  have hi (m : ℕ) : Integrable (fun w ↦ costOf E (T^[m] (x,w))) μ := by
    exact cost_int (check_m ht he x m)
  unfold score
  rw [integral_div,integral_finset_sum _ (fun m _ ↦ hi m)]
  apply congrArg (· / (n:ℝ))
  exact Finset.sum_congr rfl fun m _ ↦ total (check_m ht he x m)

theorem section_limit (ht : Ergodic T (ν.prod μ)) (he : MeasurableSet E) :
    ∀ᵐ x ∂ν, Tendsto (fun n : ℕ ↦ (∑ m ∈ Finset.range n, chance μ T E x m) / n)
      atTop (𝓝 ((ν.prod μ).real E)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod (average_event ht he)] with x hx
  have hm (n : ℕ) : Measurable fun w ↦ score T (costOf E) n (x,w) / n := by
    apply Measurable.div_const
    exact Finset.measurable_fun_sum _ fun i _ ↦ (cost_meas he).comp
      ((ht.measurable.iterate i).comp (measurable_const.prodMk measurable_id))
  have h := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1:ℝ))
    (fun n ↦ (hm n).aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ ae_of_all μ fun w ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (range_event _ _ _ _).1]
      exact (range_event _ _ _ _).2) hx
  simpa only [average_chance ht.measurable he,integral_const,probReal_univ,one_smul] using h

end Conditional

end Shorten
end
