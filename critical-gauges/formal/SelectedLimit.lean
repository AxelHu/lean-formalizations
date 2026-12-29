import Threshold

/-! Conditional critical gauges from the iterated-logarithm law for the
interpolated price. There are no stopping-time or covering assumptions.
The geometric input is a chart in each conditional cylinder. -/
noncomputable section
open FlagRecovery.Barrier.Passage MeasureTheory Measure ProbabilityTheory Filter Topology Set
open scoped ENNReal
namespace Critical.Selected

variable {J Ω E P R T : Type*} [MeasurableSpace J] [MeasurableSpace Ω]
    [Nonempty Ω] [StandardBorelSpace Ω] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace P] [MeasurableSpace R] [TopologicalSpace R]
    [FirstCountableTopology R] [CompactSpace R] [MeasurableSpace T]
    {I : Type} [Fintype I] {μ : Measure (J × Ω)} [IsProbabilityMeasure μ]
    {ν : Measure T} [IsProbabilityMeasure ν]

def gain (s : ℝ) (x info : ℕ → J × Ω → ℝ) (v : ℕ → J × Ω → I → ℝ)
    (n : ℕ) (y : J × Ω) := s * x n y - excess (v n y) (x n y) - info n y

/-- The inputs to a marked chart argument are independent of the winning
prefix and of the size of the fluctuation. Null exceptional sequences can
be discarded before forming images, even on conditional fibres. -/
structure ChartWalk (μ : Measure (J × Ω)) [IsProbabilityMeasure μ] (ν : Measure T) (P R : Type*)
    [MeasurableSpace P] [MeasurableSpace R] [TopologicalSpace R]
    (s : ℝ) (x info : ℕ → J × Ω → ℝ) (v : ℕ → J × Ω → I → ℝ) (f : J → Ω → E) where
  output : ∀ z, Measurable (f z)
  past : ℕ → J × Ω → P
  tail : ℕ → J × Ω → T
  frame : ℕ → P → R
  mp : ∀ n, Measurable (past n)
  mt : ∀ n, Measurable (tail n)
  mf : ∀ n, Measurable (frame n)
  ind : ∀ n, IndepFun (past n) (tail n) μ
  law : ∀ n, μ.map (tail n) = ν
  adapted : ∀ n m, m ≤ n → ∃ u w : P → ℝ,
    Measurable u ∧ Measurable w ∧ x m = u ∘ past n ∧ gain s x info v m = w ∘ past n
  G : ℕ → Set (R × T)
  measurable : ∀ k, MeasurableSet (G k)
  nested : Monotone G
  opened : ∀ k t, IsOpen {r | (r,t) ∈ G k}
  cell : ∀ r, ∀ᵐ t ∂ν, ∃ k, (r,t) ∈ G k
  valid : Set (J × Ω)
  full : ∀ᵐ y ∂μ, y ∈ valid
  K : ℕ → ℝ
  L : ℕ → ℝ
  hK : ∀ k, 0 < K k
  hL : ∀ k, 0 < L k
  boxes : ∀ᵐ z ∂μ.fst, ∀ k n, Windows (μ.condKernel z) (past n ∘ Prod.mk z)
    {a | (z,a) ∈ valid ∧ (frame n (past n (z,a)),tail n (z,a)) ∈ G k} (f z)
    (K k) (L k) (v n ∘ Prod.mk z) (info n ∘ Prod.mk z)

theorem selected_limit {s c a κ : ℝ} (hs : 0 < s) (hc : 0 < c) (ha : 0 < a)
    {x info : ℕ → J × Ω → ℝ} {v : ℕ → J × Ω → I → ℝ} {f : J → Ω → E}
    (W : ChartWalk μ ν P R s x info v f)
    (speed : ∀ᵐ y ∂μ, Tendsto (fun n : ℕ => x n y / n) atTop (𝓝 a))
    (peak : ∀ᵐ y ∂μ, Ties.Peak (fun n => gain s x info v n y / iteratedScale n) κ)
    (room : c * Real.sqrt (a/2) < κ) :
    ∀ᵐ z ∂μ.fst, ∃ X : Set E, MeasurableSet X ∧
      ((μ.condKernel z).map (f z)) Xᶜ = 0 ∧ Measure.mkMetric (gauge s c) X = 0 := by
  obtain ⟨H,bound⟩ := smaller_diameters hs hc
  let b (k i : ℕ) := chartOverhead I (W.K k) (W.L k) H + i
  let U k i n := test (x n) (gain s x info v n) (b k i) c
  let B (k n : ℕ) := {y | y ∈ W.valid ∧ (W.frame n (W.past n y),W.tail n y) ∈ W.G k}
  have m (k i n : ℕ) : MeasurableSet (U k i n) := by
    obtain ⟨A,ma,eq⟩ := test_from (b := b k i) (c := c) (W.adapted n n le_rfl)
    unfold U
    rw [eq]; exact ma.preimage (W.mp n)
  have firstPast (k i n : ℕ) : From (W.past n) (first (U k i) n) :=
    first_from fun j h => test_from (W.adapted n j h)
  refine cut_carrier hs hc.le W.output (uniform_frame W.measurable W.nested W.opened W.cell)
    summable_decay U B m ?_ ?_ ?_
  · intro k i
    filter_upwards [speed,peak] with y hy hp
    have pos := (hy.eventually (lt_mem_nhds ha)).and (eventually_gt_atTop 0)
    obtain ⟨n,save,ratio,nn⟩ := ((frequent_saving (x := fun j => x j y)
      (gap := fun j => gain s x info v j y) ha hy hp room (b k i)).and_eventually pos).exists
    exact ⟨n,((div_pos_iff_of_pos_right (by exact_mod_cast nn : (0:ℝ) < n)).mp ratio).le,save⟩
  · intro k i n
    obtain ⟨A,ma,eq⟩ := firstPast k i n
    rw [eq]
    refine (measure_mono_ae ?_).trans (fresh_tail (W.mp n) (W.mt n) (W.ind n) (W.law n)
      (W.mf n) ma (W.measurable k))
    filter_upwards [W.full] with y hy
    exact fun h => ⟨h.1,fun good => h.2 ⟨hy,good⟩⟩
  · filter_upwards [W.boxes] with z hz k i n
    obtain ⟨A,ma,eq⟩ := firstPast k i n
    rw [eq,preimage_inter]
    refine word_bill (ma.preimage ((W.mp n).comp measurable_prodMk_left)) (W.hK k) (W.hL k)
      ((hz k n).bill A) bound (fun a => x n (z,a)) ?_
    intro a ha
    have e : (z,a) ∈ first (U k i) n := by rw [eq]; exact ha
    exact e.1

end Critical.Selected
