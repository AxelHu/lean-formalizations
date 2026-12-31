import Readings.Grid
import Readings.Scaling

/-! # Restrictions, local patches and unrestricted scores -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Readings
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe
open scoped Matrix.Norms.Operator

section Transfer

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Fin k → ℝ} {r : ℝ}

variable {ι : Type*} [Countable ι] {c d : ℝ}

def radius (c : ℝ) (n : ℕ) := exp (-(c*n))

def Score (T : ι → Report μ f (radius c)) (d : ℝ) (x : Ω) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ i : ι, ∃ m : ℕ → ℕ, Frequent m ∧
    ∀ᶠ n in atTop, x ∈ (T i).keep (m n) ∧
      Bounds d δ (c*m n) ((T i).seen (m n) x)

variable [IsFiniteMeasure μ]

/-- One exceptional set for all exponents, indices of the countable
atlas and sample-dependent choices of times and accuracies. -/
theorem transfer (T : ι → Report μ f (radius c)) (hc : 0 < c) (hf : Measurable f) :
    ∀ᵐ x ∂μ, ∀ d : ℝ, Score T d x → Scales (μ.map f) d (f x) := by
  have h (i : ι) (j : ℕ) := (T i).compare hf (fun n ↦ exp_pos _)
    (show 0 < 1/((j:ℝ)+1) * c by positivity)
  filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (h i))] with x hx
  intro d hd ε hε
  obtain ⟨i,m,hm,hi⟩ := hd _ (show 0 < ε/4 by positivity)
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0 < ε/4 by positivity)
  have ht : Times (fun n ↦ c * m n) := (show Times _ from hm).stretch hc
  have hv : ∀ᶠ n in atTop, Bounds d (ε/2) (c * m n)
      (scaleMass (μ.map f) (f x) (c * m n)) := by
    filter_upwards [hi,hm.tendsto.eventually (hx i j)] with n hn hh
    obtain ⟨hl,hr⟩ := hh hn.1
    exact (hn.2.change hl hr).relax (by positivity) (by linarith)
  simpa only [add_halves] using at_every_depth ht (half_pos hε) hv

end Transfer

section Image

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Fin k → ℝ} {r : ℝ}

variable {ι : Type*} [Countable ι] {c d : ℝ}

variable [IsFiniteMeasure μ]

theorem image_dimension (T : ι → Report μ f (radius c)) (hc : 0 < c)
    (hf : Measurable f) (h : ∀ᵐ x ∂μ, Score T d x) : ExactDim (μ.map f) d :=
  at_output hf.aemeasurable <| by
    filter_upwards [Readings.transfer T hc hf,h] with x hx hx'
    exact hx _ hx'

/-- The dimension of a nonzero image fixes the value of any successful
collection of reports. -/
theorem ExactDim.unique {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {ρ : Measure Y}
    {a b : ℝ} (ha : ExactDim ρ a) (hb : ExactDim ρ b) (hp : ρ ≠ 0) : a = b := by
  haveI : NeBot (ae ρ) := ae_neBot.mpr hp
  obtain ⟨y,hy,hz⟩ := (ha.and hb).exists
  exact tendsto_nhds_unique hy.2 hz.2

end Image

section LocalImage

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Fin k → ℝ} {r : ℝ}

variable {ι : Type*} [Countable ι] {c d : ℝ}

/-- The first measure of a cell is evaluated before restricting the
original distribution to the final domain. -/
def projected (μ : Measure Ω) (f : Ω → Fin k → ℝ) (P : ℕ → Set Ω) (c : ℝ)
    (n : ℕ) (x : Ω) :=
  price μ (tile (radius c n) ∘ f) (P n) (tile (radius c n) (f x))

structure Patch (U : Set Ω) where
  region : ℕ → Set Ω
  events : ∀ n, MeasurableSet (region n)
  inside : ∀ n, region n ⊆ U

variable {U : Set Ω} [IsFiniteMeasure μ]

def Patch.report (P : Patch U) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hf : Measurable (U.indicator f)) (c : ℝ) :
    Report (μ.restrict U) (U.indicator f) (radius c) where
  keep := P.region
  weight n := price μ (tile (radius c n) ∘ f) (P.region n)
  bound := μ univ
  finite := measure_ne_top μ univ
  budget n := by
    let r := radius c n
    have hc (b : BoxId k) : MeasurableSet {x | (tile r ∘ U.indicator f) x = b} :=
      measurableSet_eq_fun ((tile_m k r).comp hf) measurable_const
    have he : price μ (tile r ∘ f) (P.region n) =
        price μ (tile r ∘ U.indicator f) (P.region n) := by
      funext b
      unfold price
      congr 1
      ext x
      simp only [fibre,mem_inter_iff,mem_setOf_eq,Function.comp_apply]
      exact and_congr_right fun h ↦ by rw [Set.indicator_of_mem (P.inside n h)]
    rw [he,total hc (P.events n)]
    exact measure_mono (subset_univ _)
  pay n b := by
    apply (Measure.restrict_le_self _).trans
    apply measure_mono
    intro x hx
    refine ⟨hx.1,?_⟩
    simpa only [Set.mem_setOf_eq,Function.comp_apply,Set.indicator_of_mem (P.inside n hx.1)]
      using hx.2

def LocalScore (μ : Measure Ω) (U : Set Ω) (f : Ω → Fin k → ℝ)
    (P : ι → Patch U) (c d : ℝ) (x : Ω) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ i : ι, ∃ m : ℕ → ℕ, Frequent m ∧ ∀ᶠ n in atTop,
    x ∈ (P i).region (m n) ∧
      Bounds d δ (c*m n) (projected μ f (P i).region c (m n) x)

theorem local_image (P : ι → Patch U) (hc : 0 < c)
    (hU : MeasurableSet U) (hf : Measurable (U.indicator f))
    (h : ∀ᵐ x ∂μ.restrict U, LocalScore μ U f P c d x) :
    ExactDim ((μ.restrict U).map f) d := by
  rw [← Measure.map_congr (indicator_ae_eq_restrict (f := f) hU)]
  apply image_dimension (fun i ↦ (P i).report μ hf c) hc hf
  filter_upwards [h,ae_restrict_mem hU] with x hx hx'
  intro a ha
  obtain ⟨i,m,hm,hi⟩ := hx _ ha
  refine ⟨i,m,hm,?_⟩
  filter_upwards [hi] with n hn
  exact ⟨hn.1, by simpa only [Report.seen,Patch.report,indicator_of_mem hx',projected]
    using hn.2⟩

end LocalImage

end Readings
end
