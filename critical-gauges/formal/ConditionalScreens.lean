import GaugeEvents
import VisibleLabels

/-! A countable conditional cover theorem. The mass paid for a stopped
prefix can be disintegrated after the recurrence argument. -/
noncomputable section
open FlagRecovery.Barrier.Passage MeasureTheory Measure Metric Filter Topology Set
open scoped ENNReal
namespace Critical.Selected

variable {E : Type*} [MetricSpace E]

/-- Countably many words, each with its own countable cover. -/
def Cover (s c : ℝ) (X : Set E) (p : ℝ≥0∞) : Prop :=
  ∃ (J : Type) (_ : Countable J) (Y : J → Set E), X ⊆ ⋃ i, Y i ∧
    ∑' i, gauge s c (ediam (Y i)) ≤ p

theorem cover_combine {s c : ℝ} {X : Set E} {I : Type} [Countable I]
    (V : I → Set E) (p : I → ℝ≥0∞) (b : ℝ≥0∞)
    (sub : X ⊆ ⋃ i, V i) (m : ∑' i, p i ≤ 1)
    (cov : ∀ i, Cover s c (V i) (p i * b)) :
    Cover s c X b := by
  choose J inst Y incl charge using cov
  letI (i : I) : Countable (J i) := inst i
  refine ⟨Σ i, J i, inferInstance,fun k => Y k.1 k.2,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (sub hx)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (incl i hi)
    exact mem_iUnion.mpr ⟨⟨i,j⟩,hj⟩
  · rw [ENNReal.tsum_sigma']
    exact (ENNReal.tsum_le_tsum charge).trans (by
      rw [ENNReal.tsum_mul_right]
      exact (mul_le_mul' m (le_refl b)).trans (one_mul b).le)

variable [MeasurableSpace E] [BorelSpace E]

theorem limsup_null {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    {A : ℕ → Set E} {p : ℕ → ℝ≥0∞} (sum : ∑' n, p n ≠ ∞)
    (cov : ∀ n, Cover s c (A n) (p n)) :
    Measure.mkMetric (gauge s c) (limsup A atTop) = 0 := by
  choose I inst Y sub charge using cov
  letI (i : ℕ) : Countable (I i) := inst i
  exact measure_mono_null (limsup_le_limsup (Eventually.of_forall sub))
    (cover_null hs hc Y sum charge)

variable {J : Type*} [MeasurableSpace J] [Nonempty E] [StandardBorelSpace E]
    {μ : Measure (J × E)} [IsProbabilityMeasure μ]

/-- One copy of the mass bound suffices in the joint law. The approximation
arrays can be arbitrary sets: the output carrier is Borel. -/
theorem conditional_carrier {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    (Y : ℕ → ℕ → Set (J × E))
    {δ : ℕ → ℝ≥0∞} (small : Tendsto δ atTop (𝓝 0))
    (bad : ∀ k n, μ (Y k n)ᶜ ≤ δ k)
    {p : ℕ → ℕ → ℝ≥0∞} (summable : ∀ k, ∑' n, p k n ≠ ∞)
    (cov : ∀ k n ω, Cover s c (Prod.mk ω ⁻¹' Y k n) (p k n)) :
    ∀ᵐ ω ∂μ.fst, ∃ X : Set E, MeasurableSet X ∧
      μ.condKernel ω Xᶜ = 0 ∧ Measure.mkMetric (gauge s c) X = 0 := by
  let G := ⋃ k, limsup (Y k) atTop
  have all : μ Gᶜ = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto small
    filter_upwards with k
    refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans (missed (bad k))
    exact subset_iUnion (fun i => limsup (Y i) atTop) k
  have ae : ∀ᵐ z ∂μ, z ∈ G := ae_iff.mpr all
  rw [← μ.disintegrate μ.condKernel] at ae
  filter_upwards [Measure.ae_ae_of_ae_compProd ae] with ω hω
  let H := Prod.mk ω ⁻¹' G
  let ν := Measure.mkMetric (gauge s c) (X := E)
  refine ⟨toMeasurable ν H,measurableSet_toMeasurable _ _,?_,?_⟩
  · exact ae_iff.mp (hω.mono fun x hx => subset_toMeasurable ν H hx)
  rw [measure_toMeasurable]
  unfold H G
  rw [preimage_iUnion]
  apply measure_iUnion_null
  intro k
  have e : Prod.mk ω ⁻¹' limsup (Y k) atTop =
      limsup (fun n => Prod.mk ω ⁻¹' Y k n) atTop := by
    ext x
    simp only [mem_preimage,mem_limsup_iff_frequently_mem]
  rw [e]
  exact limsup_null hs hc (summable k) (fun n => cov k n ω)

end Critical.Selected
