import SortedCharges

/-! Threshold theorem including changes of the last paid direction. The
only asymptotic estimates used are individual drifts, scalar LILs and
bounded centering errors. No joint LIL or energy path hypothesis occurs. -/

noncomputable section
open FlagRecovery.Barrier.Passage MeasureTheory Measure Filter Topology Set
namespace Critical.Selected

variable {J Ω E P R T V : Type*} [MeasurableSpace J] [MeasurableSpace Ω]
    [Nonempty Ω] [StandardBorelSpace Ω] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace P] [MeasurableSpace R] [TopologicalSpace R]
    [FirstCountableTopology R] [CompactSpace R] [MeasurableSpace T]
    {d : ℕ} {μ : Measure (J × Ω)} [IsProbabilityMeasure μ] {ν : Measure T} [IsProbabilityMeasure ν]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem tied_singularity {a : Fin d → ℝ} (pos : ∀ i, 0 < a i)
    {q : Fin d} {θ h : ℝ} (ht : θ ∈ Ioc (0:ℝ) 1)
    (paid : IsLeast (pay q θ a '' univ) h)
    {info : ℕ → J × Ω → ℝ} {v : ℕ → J × Ω → Fin d → ℝ} {f : J → Ω → E}
    (W : ChartWalk μ ν P R (level q θ) (fun n y => lastSide q (v n y)) info v f)
    (rate : ∀ i, ∀ᵐ y ∂μ, Tendsto (fun n : ℕ => v n y i / n) atTop (𝓝 (a i)))
    (L : Equiv.Perm (Fin d) → V) (S : J × Ω → ℕ → V →ₗ[ℝ] ℝ)
    (miss : 0 ∉ convexHull ℝ (L '' {σ ∈ univ | pay q θ a σ = h}))
    (scalar : ∀ z : V, ∀ᵐ y ∂μ, Ties.Peak (fun n => S y n z / iteratedScale n) ‖z‖)
    (approx : ∀ σ, ∀ᵐ y ∂μ, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |pay q θ (v n y) σ - info n y - n * (pay q θ a σ - h) - S y n (L σ)| ≤ B) :
    ∃ z ∈ convexHull ℝ (L '' {σ ∈ univ | pay q θ a σ = h}), 0 < ‖z‖ ∧
      (∀ w ∈ convexHull ℝ (L '' {σ ∈ univ | pay q θ a σ = h}), ‖z‖ ≤ ‖w‖) ∧
      (∀ᵐ y ∂μ, limsup (fun n => gain (level q θ) (fun j b => lastSide q (v j b))
        info v n y / iteratedScale n) atTop = ‖z‖) ∧
      ∀ c : ℝ, 0 < c → c * Real.sqrt (lastSide q a/2) < ‖z‖ →
        ∀ᵐ b ∂μ.fst, ∃ X : Set E, MeasurableSet X ∧
          ((μ.condKernel b).map (f b)) Xᶜ = 0 ∧ Measure.mkMetric (gauge (level q θ) c) X = 0 := by
  obtain ⟨z,hz,nz,best,both⟩ := Ties.tied_fluctuation finite_univ
    (fun y n => pay q θ (v n y)) (fun y n => info n y) _ _ paid L S miss scalar
    (fun σ _ => approx σ)
  have eq (u : Fin d → ℝ) : Ties.price univ (pay q θ u) =
      level q θ * lastSide q u - excess u (lastSide q u) :=
    (dual_identity q ht u).csInf_eq
  simp only [eq] at both
  refine ⟨z,hz,nz,best,both.mono (fun _ h => h.2),fun c hc hroom => ?_⟩
  refine selected_limit (level_pos q ht) hc (show 0 < lastSide q a from pos _) W ?_
    (both.mono fun _ h => h.1) hroom
  filter_upwards [eventually_all.mpr rate] with y hy
  exact sorted_speed q (v := fun n => v n y) hy

end Critical.Selected
