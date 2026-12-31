import Thickness.Budget
import Mathlib.MeasureTheory.Integral.Prod

/-! # Costs on the iid tape -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Thickness

section Block

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A M Y : Type*} [MeasurableSpace A]
    [MeasurableSpace M] [MeasurableSpace Y] {p : Measure A} [IsProbabilityMeasure p]
    {v : (ℕ → A) → Y} {n : ℕ}

def blockLaw (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :=
  (iid p).map (takeWord n)

instance prob_block (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :
    IsProbabilityMeasure (blockLaw p n) :=
  Measure.isProbabilityMeasure_map (measurable_takeWord n).aemeasurable

theorem separate (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) (hv : Measurable v) :
    MeasurePreserving (fun w => (takeWord n w,v (tailSeq n w))) (iid p)
      ((blockLaw p n).prod ((iid p).map v)) := by
  refine ⟨(measurable_takeWord n).prodMk (hv.comp (measurable_tailSeq _)),?_⟩
  obtain ⟨P,hP,e⟩ := split_iid p n
  have h := congrArg Measure.fst e
  rw [Measure.fst_prod] at h
  change ((iid p).map _).map Prod.fst = P at h
  rw [Measure.map_map measurable_fst ((measurable_takeWord n).prodMk (measurable_tailSeq n))] at h
  change blockLaw p n = P at h
  have h' := Measure.map_prod_map P (iid p) measurable_id hv
  rw [Measure.map_id,← e,Measure.map_map (measurable_id.prodMap hv)
    ((measurable_takeWord n).prodMk (measurable_tailSeq n))] at h'
  rw [h]
  exact h'.symm

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M]
    [Nonempty M] [Subsingleton M] [StandardBorelSpace Y] [Nonempty Y]
    {m : A → M} {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [MeasurableMul₂ G] [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

def actBlock (L : A → G) (n : ℕ) (z : (Fin n → A) × Y) :=
  position L z.1 • z.2

/-- For the full word use exactly the observational information
identity, including when the step alphabet has infinite entropy. -/
theorem block_upper {b : ℝ} (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hB : Budget (blockLaw p n) ((iid p).map v) (actBlock L n) b) :
    0 ≤ b ∧ n • excess (iid p) (marks m) first v ≤ ENNReal.ofReal b := by
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) hv.aemeasurable
  have hf : Measurable (actBlock (Y := Y) L n) :=
    ((measurable_position hL n).comp measurable_fst).smul measurable_snd
  let e := fun w => (takeWord n w,v (tailSeq n w))
  have h₁ : MeasurePreserving e (iid p) ((blockLaw p n).prod ((iid p).map v)) :=
    separate p n hv
  have h₂ : v =ᵐ[iid p] actBlock L n ∘ e := equivariant_word he n
  have hstat : ((blockLaw p n).prod ((iid p).map v)).map (actBlock L n) = (iid p).map v := by
    rw [← h₁.map_eq,Measure.map_map hf h₁.measurable]
    exact Measure.map_congr h₂.symm
  refine ⟨?_,?_⟩
  · have hp := hB.test hf hstat (measurable_const (a := (0:ℝ)))
      (f := fun _ => 0) continuous_const (K := 0) (fun _ => by simp)
    simpa using hp
  have h := hB.information hf hstat
  rw [← Probe.info_pull h₁ measurable_fst hf] at h
  rw [← word_total hL hm hv he,Probe.trivial_base (measurable_marks hm) (measurable_takeWord n) hv]
  have hpair : (fun w => (takeWord n w,v w)) =ᵐ[iid p]
      fun w => ((Prod.fst ∘ e) w,(actBlock L n ∘ e) w) :=
    h₂.mono fun _ hw => Prod.ext rfl hw
  rw [Probe.info,Measure.map_congr hpair,Measure.map_congr h₂]
  exact h

end Block

section Growth

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A M Y : Type*} [MeasurableSpace A]
    [MeasurableSpace M] [MeasurableSpace Y] {p : Measure A} [IsProbabilityMeasure p]
    {v : (ℕ → A) → Y} {n : ℕ}
variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M]
    [Nonempty M] [Subsingleton M] [StandardBorelSpace Y] [Nonempty Y]
    {m : A → M} {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [MeasurableMul₂ G] [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

/-- Only an upper limit along a suitable subsequence is needed.
No moment of the observation, or entropy bound on a letter, occurs. -/
theorem rate_bound {b : ℝ} (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      Budget (blockLaw p n) ((iid p).map v) (actBlock L n) (n*(b+ε))) :
    0 ≤ b ∧ excess (iid p) (marks m) first v ≤ ENNReal.ofReal b := by
  have hstep (ε : ℝ) (hε : 0 < ε) :
      0 ≤ b + ε ∧ excess (iid p) (marks m) first v ≤ ENNReal.ofReal (b + ε) := by
    obtain ⟨n,hn,hb⟩ := h ε hε
    obtain ⟨hp,hi⟩ := block_upper hL hm hv he hb
    rw [nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] at hi
    exact ⟨nonneg_of_mul_nonneg_right hp (by positivity),
      (ENNReal.mul_le_mul_iff_right (by positivity) (ENNReal.natCast_ne_top n)).mp hi⟩
  have ht : Tendsto (fun n : ℕ => b + 1/((n:ℝ)+1)) atTop (𝓝 b) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add b
  exact ⟨ge_of_tendsto ht (Eventually.of_forall fun _ => (hstep _ (by positivity)).1),
    ge_of_tendsto (ENNReal.tendsto_ofReal ht)
      (Eventually.of_forall fun _ => (hstep _ (by positivity)).2)⟩

/-- Word-dependent costs are enough when the same bound holds for
all input points. No measurable choice of volume certificates is used. -/
theorem word_charges {b : ℝ} (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (h : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (C : (Fin n → A) → ℝ),
      0 < n ∧ Integrable C (blockLaw p n) ∧
      (∀ r : ℝ, 0 < r → ∀ᵐ a ∂blockLaw p n, Wide ((iid p).map v)
        (fun y => position L a • y) (fun _ => C a) r) ∧
      (∫ z, C z ∂blockLaw p n) ≤ n*(b+ε)) :
    0 ≤ b ∧ excess (iid p) (marks m) first v ≤ ENNReal.ofReal b := by
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) hv.aemeasurable
  apply rate_bound hL hm hv he
  intro ε hε
  obtain ⟨n,C,hn,hi,hw,hc⟩ := h ε hε
  have hC : Integrable (fun z : (Fin n → A) × Y => C z.1)
      ((blockLaw p n).prod ((iid p).map v)) :=
    Integrable.comp_fst hi _
  refine ⟨n,hn,?_⟩
  apply budget_of_uniform (T := actBlock L n) hC
  · exact hw
  rw [integral_fun_fst,probReal_univ,one_smul]
  exact hc

end Growth

end LocalTest.Masked.Thickness
end
