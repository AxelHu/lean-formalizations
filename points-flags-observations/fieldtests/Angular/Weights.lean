import Readings.Menu

/-! # Cell weights and conditional bids -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Angular
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe Readings
open scoped Matrix.Norms.Operator

section CellPrices

variable {Ω V U W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSingletonClass V] [MeasurableSingletonClass U] [MeasurableSingletonClass W]
    [Countable V] [Countable U] [Countable W]
    {R : Ω → V} {Y : Ω → U} {Z : Ω → W} {x : Ω} {ρ : Measure Ω}

def pair (R : Ω → V) (Y : Ω → U) (x : Ω) := (R x,Y x)

def cell (ρ : Measure Ω) (Y : Ω → U) (u : U) := ρ {y | Y y = u}

def offer (ρ : Measure Ω) (R : Ω → V) (Y : Ω → U) (v : V) (u : U) :=
  cell ρ (pair R Y) (v,u) / cell ρ R v

omit [MeasurableSingletonClass V] [MeasurableSingletonClass U] [Countable V] [Countable U] in
lemma pair_m (hr : Measurable R) (hy : Measurable Y) : Measurable (pair R Y) :=
  hr.prodMk hy

omit [Countable U] in
lemma level (hy : Measurable Y) (u : U) : MeasurableSet {x | Y x = u} :=
  hy (measurableSet_singleton u)

lemma cellwise (ρ : Measure Ω) (hy : Measurable Y) :
    ∑' u, cell ρ Y u = ρ univ := by
  simpa only [price,fibre,univ_inter,cell] using Readings.total
    (μ := ρ) (level hy) MeasurableSet.univ

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
lemma addition (ρ : Measure Ω) (R : Ω → V) (hy : Measurable Y) (v : V) :
    ∑' u, cell ρ (pair R Y) (v,u) ≤ cell ρ R v := by
  let S (u : U) := {x | R x = v ∧ Y x = u}
  have he (u : U) : cell ρ (pair R Y) (v,u) = ρ (S u) := by
    simp only [cell,S,pair,Prod.mk.injEq]
  have h₀ : ∑' u, ρ (S u) = ρ {x | R x = v} := by
    let τ := ρ.restrict {x | R x = v}
    have h₁ (u : U) : ρ (S u) = τ {x | Y x = u} := by
      unfold τ
      rw [Measure.restrict_apply (level hy u),Set.inter_comm]
      rfl
    simp_rw [h₁]
    exact (cellwise τ hy).trans (Measure.restrict_apply_univ _)
  simp_rw [he]
  exact h₀.le

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
lemma offer_total (ρ : Measure Ω) (R : Ω → V) (hy : Measurable Y) (v : V) : ∑' u, offer ρ R Y v u ≤ 1 := by
  simp only [offer,div_eq_mul_inv,ENNReal.tsum_mul_right]
  exact (mul_le_mul_left (addition ρ R hy v) _).trans (ENNReal.mul_inv_le_one _)

end CellPrices

section Bids

variable {Ω V U W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSingletonClass V] [MeasurableSingletonClass U] [MeasurableSingletonClass W]
    [Countable V] [Countable U] [Countable W]
    {R : Ω → V} {Y : Ω → U} {Z : Ω → W} {x : Ω} {ρ : Measure Ω}

def bid (ρ σ : Measure Ω) (R : Ω → V) (Y : Ω → U) (b : V × U) :=
  cell ρ R b.1 * offer σ R Y b.1 b.2

lemma bid_total (ρ : Measure Ω) [IsProbabilityMeasure ρ] (σ : Measure Ω)
    (hr : Measurable R) (hy : Measurable Y) :
    ∑' b, bid ρ σ R Y b ≤ 1 := by
  unfold bid
  rw [ENNReal.tsum_prod (f := fun v u ↦ cell ρ R v * offer σ R Y v u)]
  have h (v : V) : (∑' u, cell ρ R v * offer σ R Y v u) ≤ cell ρ R v := by
    rw [ENNReal.tsum_mul_left]
    simpa only [mul_one] using mul_le_mul_right (offer_total σ R hy v) (cell ρ R v)
  exact (ENNReal.tsum_le_tsum h).trans_eq ((cellwise ρ hr).trans measure_univ)

/-- A direct comparison avoiding versions of the conditional kernel
on the null values of the retained label. -/
theorem compare (ρ : Measure Ω) [IsProbabilityMeasure ρ] (σ : Measure Ω)
    (hr : Measurable R) (hy : Measurable Y) (a : ℝ≥0∞) :
    ρ {x | cell ρ (pair R Y) (pair R Y x) < a * bid ρ σ R Y (pair R Y x)} ≤ a := by
  have h := overcharge ρ (pair R Y) univ (bid ρ σ R Y) a
  have hh := h.trans (mul_le_mul_right (bid_total ρ σ hr hy) a)
  simpa only [price,fibre,univ_inter,cell,mem_univ,true_and,mul_one] using hh

omit [MeasurableSpace U] [MeasurableSingletonClass U] in
lemma positive (ρ : Measure Ω) (Y : Ω → U) : ∀ᵐ x ∂ρ, cell ρ Y (Y x) ≠ 0 := by
  have h (u : U) : ∀ᵐ x ∂ρ, Y x = u → cell ρ Y u ≠ 0 := by
    by_cases hu : cell ρ Y u = 0
    · have h₀ : ∀ᵐ x ∂ρ, Y x ≠ u := by simpa only [ae_iff,not_not,cell] using hu
      exact h₀.mono fun x hx he ↦ (hx he).elim
    · exact ae_of_all _ fun _ _ ↦ hu
  exact (ae_all_iff.mpr h).mono fun x hx ↦ hx _ rfl

end Bids

section CellKernel

variable {Ω V U W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSingletonClass V] [MeasurableSingletonClass U] [MeasurableSingletonClass W]
    [Countable V] [Countable U] [Countable W]
    {R : Ω → V} {Y : Ω → U} {Z : Ω → W} {x : Ω} {ρ : Measure Ω}

variable {D T : Type*} [MeasurableSpace D] [MeasurableSpace T]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → D} {h : Ω → T} {f : T → D}
    {a : ℝ≥0∞}

lemma measurable_cell (κ : Kernel D Ω) (hy : Measurable Y) :
    Measurable (fun b : D × U ↦ cell (κ b.1) Y b.2) :=
  measurable_from_prod_countable_left fun u ↦ κ.measurable_coe (level hy u)

lemma measurable_sample (κ : Kernel D Ω) {d : T → D} {u : T → U}
    (hy : Measurable Y) (hd : Measurable d) (hu : Measurable u) :
    Measurable fun t ↦ cell (κ (d t)) Y (u t) :=
  (measurable_cell κ hy).comp (hd.prodMk hu)

lemma measurable_bid (κ : Kernel T Ω) (ξ : Kernel D Ω) (hf : Measurable f)
    (hr : Measurable R) (hy : Measurable Y) :
    Measurable fun b : T × Ω ↦ bid (κ b.1) (ξ (f b.1)) R Y (pair R Y b.2) :=
  (measurable_sample κ hr measurable_fst (hr.comp measurable_snd)).mul
    ((measurable_sample ξ (pair_m hr hy) (hf.comp measurable_fst)
      ((pair_m hr hy).comp measurable_snd)).div
        (measurable_sample ξ hr (hf.comp measurable_fst) (hr.comp measurable_snd)))

end CellKernel

end Angular
end
