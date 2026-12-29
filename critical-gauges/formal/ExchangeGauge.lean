import ObservableTrace

/-! Joint critical gauge test using the non-point contrast law for
a shuffled pair. No trace rigidity or convex separation is assumed. -/
noncomputable section
open MeasureTheory Measure Filter Topology Set
open FlagRecovery.Barrier.Passage
open InnerProductSpace FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected
open Critical.Shuffle

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A] [Nonempty A]
    [Countable A] [StandardBorelSpace A] {p : Measure (M × A)} [IsProbabilityMeasure p]
    {E R W : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace R] [TopologicalSpace R] [CompactSpace R] [FirstCountableTopology R]
    [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {d : ℕ}

    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

theorem exchange_gauge (b : M × A) (π : W → Paths M A) (law : MeasurePreserving π ν (marked p))
    {a : Fin d → ℝ} (pos : ∀ i, 0 < a i) {q : Fin d} {θ h : ℝ}
    (ht : θ ∈ Ioc (0:ℝ) 1) (paid : criticalPrice q θ a = h)
    {v : ℕ → Paths M A → Fin d → ℝ} {f : (ℕ → M) → (ℕ → A) → E}
    (data : ∀ n, ∃ u : (Fin n → M × A) → Fin d → ℝ,
      Measurable u ∧ v n = u ∘ pastOf n pack)
    (g : Geometry p R v f)
    (rate : ∀ i, ∀ᵐ y ∂marked p, Tendsto (fun n : ℕ => v n y i / n) atTop (𝓝 (a i)))
    (u : Fin d → U) (mean total : U →ₗ[ℝ] ℝ) (tr : U)
    (L : U →ₗ[ℝ] Lp ℝ 2 ν) (info : Lp ℝ 2 ν) (shift : W ≃ᵐ W) (past : Past W)
    (act : PastAction ν shift past)
    (diff : ∀ z, Tick past shift (L z)) (iy : Tick past shift info)
    (external : Principles ν)
    {r : ℝ} (agrees : mean ∘ u = a) (fixed : ∀ i, total (u i) = r)
    (different : h * total tr ≠ level q θ * r * mean tr)
    (F : U → (ℕ → M × A) → ℕ → ℝ) (meas : ∀ z n, Measurable fun x => F z x n)
    (reads : ∀ n y i, v n y i = F (u i) (pack y) n)
    (coord : ∀ z, ∀ᵐ w ∂ν, ∃ C, ∀ n : ℕ,
       |F z (pack (π w)) n - n * mean z - addUp shift (L z) w n| ≤ C)
    (η : Measure Ω) [IsProbabilityMeasure η] (B : Ω → Plan)
    (mc : ∀ i, Measurable fun w => (B w).cut i)
    (mp : ∀ n i, Measurable fun w => (B w).perm n i)
    (j : Ω × (ℕ → M × A) → ℕ → ℕ)
    {s : Set (SLg ι)} (dense : DenseIn entries s)
    (H : Submonoid (SLg ι × SLg ι))
    (diag : ∀ x ∈ s, (x,x) ∈ H)
    (swap : ∀ x ∈ s, ∀ y ∈ s, (x*y,y*x) ∈ H)
    (clt : DenseIn (pair (entries (n := ι))) (H : Set (SLg ι × SLg ι)) →
      ∀ z, (¬ ∃ t : ℝ, z = t • tr) → ∃ (ρ : Measure ℝ) (_ : IsProbabilityMeasure ρ),
      ρ ≠ Measure.dirac 0 ∧ TendstoInDistribution
        (contrast Prod.snd (exchanged (fun w => (B w).reorder)) (boundary B j) (F z))
        atTop id (fun _ => η.prod (Shuffle.letters p)) ρ)
    (signal : ∀ᵐ w ∂ν, ∀ n : ℕ,
      -Real.log ((p.condKernel ((π w).1 n)).real {(π w).2 n}) - h = info (shift^[n] w)) :
    let prices := centeredPrice (modelMap L info) (modelInfo L info) ∘ priceForm q θ u
    ∃ z ∈ convexHull ℝ (prices '' {σ ∈ univ | pay q θ a σ = h}), 0 < ‖z‖ ∧
      (∀ u ∈ convexHull ℝ (prices '' {σ ∈ univ | pay q θ a σ = h}), ‖z‖ ≤ ‖u‖) ∧
      (∀ᵐ y ∂marked p, limsup (fun n => (criticalPrice q θ (v n y) -
        observed p n y) / iteratedScale n) atTop = ‖z‖) ∧
      ∀ c : ℝ, 0 < c → c * Real.sqrt ((lastSide q a) / Real.log 2) < ‖z‖ / Real.log 2 →
        ∀ᵐ m ∂stream p.fst, ∃ X : Set E, MeasurableSet X ∧
          ((infinitePi (fun i => p.condKernel (m i))).map (f m)) Xᶜ = 0 ∧
            Measure.mkMetric (binaryGauge (level q θ) c) X = 0 := by
  apply scalar_gauge b π law pos ht paid data g rate u mean total tr L info shift past
    act diff iy external agrees fixed _ different _ signal
  · apply plan_trace p η B mc mp j dense H diag swap L info tr F
      (fun z => bill p (mean z - h)) _ clt
    intro z hz
    apply symmetric_track law _ (meas z) shift info (mean z) h signal
    rw [← hz]
    exact coord z
  · intro i
    filter_upwards [coord (u i)] with w hw
    obtain ⟨C,hC⟩ := hw
    refine ⟨C,Eventually.of_forall fun n => ?_⟩
    rw [reads,← agrees]
    exact hC n

end Critical.Selected
