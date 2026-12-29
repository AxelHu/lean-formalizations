import GaugedCovers
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The countable cover and selected-time arguments for the critical gauge.
In particular the selected events need not be independent. -/

noncomputable section
namespace Critical.Selected
open FlagRecovery.Barrier.Passage MeasureTheory Measure Metric Filter Topology Set
open scoped ENNReal

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- A summable sequence of countable covers. The mesh bound is a consequence
of the prices, so no separate convergence hypothesis on diameters appears. -/
theorem cover_null {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    {I : ℕ → Type*} [∀ n, Countable (I n)] (Y : ∀ n, I n → Set E)
    {p : ℕ → ℝ≥0∞} (sum : ∑' n, p n ≠ ∞)
    (charge : ∀ n, ∑' j, gauge s c (ediam (Y n j)) ≤ p n) :
    Measure.mkMetric (gauge s c) (limsup (fun n => ⋃ i, Y n i) atTop) = 0 := by
  let B (k : ℕ) := ∑' n, p (n+k)
  have van : Tendsto B atTop (𝓝 0) := ENNReal.tendsto_sum_nat_add p sum
  let r (k : ℕ) := (B k) ^ s⁻¹
  have zero : Tendsto r atTop (𝓝 0) := by
    have z := (ENNReal.continuous_rpow_const (y := s⁻¹)).continuousAt.tendsto.comp van
    simpa [Function.comp_def,ENNReal.zero_rpow_of_pos (inv_pos.mpr hs)] using z
  let J (k : ℕ) := Σ n, I (n+k)
  let Z (k : ℕ) (j : J k) := Y (j.1+k) j.2
  have bills (k : ℕ) : ∑' j, gauge s c (ediam (Z k j)) ≤ B k := by
    unfold J Z
    rw [ENNReal.tsum_sigma']
    exact ENNReal.tsum_le_tsum fun n => charge (n+k)
  have mesh (k : ℕ) (j : J k) : ediam (Z k j) ≤ r k := by
    apply (ENNReal.rpow_le_rpow_iff hs).mp
    rw [show r k = _ from rfl, ENNReal.rpow_inv_rpow hs.ne']
    exact (gauge_lower s hc _).trans
      ((ENNReal.le_tsum (f := fun i => gauge s c (ediam (Z k i))) j).trans (bills k))
  have cov (k : ℕ) : limsup (fun n => ⋃ i, Y n i) atTop ⊆ ⋃ j, Z k j := by
    intro x hx
    obtain ⟨m,hm,mem⟩ := frequently_atTop.mp (mem_limsup_iff_frequently_mem.mp hx) k
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp mem
    exact mem_iUnion.mpr ⟨⟨n,i⟩,hi⟩
  refine le_antisymm ?_ bot_le
  apply (mkMetric_le_liminf_tsum _ r zero Z
    (Eventually.of_forall mesh) (Eventually.of_forall cov) (gauge s c)).trans
  exact (liminf_le_liminf (Eventually.of_forall bills)).trans_eq van.liminf_eq

theorem priced_limsup {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    {Y : ℕ → Set E} {p : ℕ → ℝ} (nn : ∀ n, 0 ≤ p n) (sum : Summable p)
    (h : ∀ n, Priced (gauge s c) (Y n) (p n)) :
    Measure.mkMetric (gauge s c) (limsup Y atTop) = 0 := by
  choose J inst t sub bill using h
  letI (n : ℕ) : Fintype (J n) := inst n
  have b : ∑' n, ENNReal.ofReal (p n) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg nn sum]
    exact ENNReal.ofReal_ne_top
  have e := cover_null hs hc t b (fun n => by rw [tsum_fintype]; exact bill n)
  exact measure_mono_null (limsup_le_limsup (Eventually.of_forall sub)) e

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Failure at all sufficiently late selected times has probability at most
the common one-time failure bound. No adaptedness or independence is needed. -/
theorem missed {A : ℕ → Set Ω} {b : ℝ≥0∞} (bad : ∀ n, μ (A n)ᶜ ≤ b) :
    μ (limsup A atTop)ᶜ ≤ b := by
  let F (k : ℕ) := ⋂ n ≥ k, (A n)ᶜ
  have eq : (limsup A atTop)ᶜ = ⋃ k, F k := by
    ext x
    simp only [F, mem_compl_iff,mem_limsup_iff_frequently_mem,not_frequently,
      eventually_atTop, mem_iUnion, mem_iInter]
  have mono : Monotone F := by
    intro i j h x hx
    simp only [F, mem_iInter] at *
    exact fun n hn => hx n (h.trans hn)
  rw [eq,mono.measure_iUnion]
  exact iSup_le fun n => (measure_mono (iInter₂_subset n le_rfl)).trans (bad n)

end Critical.Selected
