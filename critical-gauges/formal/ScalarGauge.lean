import PriceModel

/-! The common scalar space may be singular. The hypothesis on the
information can be checked one letter at a time. -/
noncomputable section
open MeasureTheory Measure Filter Topology Set
open FlagRecovery.Barrier.Passage
open InnerProductSpace FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A] [Nonempty A]
    [Countable A] [StandardBorelSpace A] {p : Measure (M × A)} [IsProbabilityMeasure p]
    {E R W : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace R] [TopologicalSpace R] [CompactSpace R] [FirstCountableTopology R]
    [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {d : ℕ}

    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

theorem scalar_inclusive (b : M × A) (π : W → Paths M A) (law : MeasurePreserving π ν (marked p))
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
    (rigid : ∀ x : U, L x = info → ∃ t : ℝ, x = t • tr)
    (different : h * total tr ≠ level q θ * r * mean tr ∨
      ∀ t : ℝ, t * total tr = level q θ * r → L (t • tr) ≠ info)
    (coord : ∀ i, ∀ᵐ w ∂ν, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |v n (π w) i - n * a i - addUp shift (L (u i)) w n| ≤ B)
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
  let F := modelSpace L info
  letI : FiniteDimensional ℝ F := model_finite L info
  letI : MeasurableSpace F := borel F
  letI bF : BorelSpace F := ⟨rfl⟩
  obtain ⟨d,fw,ev⟩ := realize (F := F) act (model_ticks diff iy)
  obtain ⟨asip,lil⟩ := external F
  have pres := act.ergodic.toMeasurePreserving
  apply action_inclusive (V := F) (bV := bF) b π law pos ht paid data g rate u mean total tr
    (modelMap L info) (modelInfo L info) d shift past fw asip lil agrees fixed
      (fun z hz => rigid z (congrArg Subtype.val hz))
      (different.imp_right fun h t t₁ eq => h t t₁ (congrArg Subtype.val eq))
  · intro i
    filter_upwards [coord i,model_sum ev pres (modelMap L info (u i))] with w hw eq
    obtain ⟨B,hB⟩ := hw
    refine ⟨B,?_⟩
    filter_upwards [hB] with n hn
    erw [eq n]
    exact hn
  · filter_upwards [signal,model_sum ev pres (modelInfo L info)] with w hw eq
    apply Eventually.of_forall
    intro n
    erw [eq n]
    change observed p n (π w) - n * h = ∑ i ∈ Finset.range n, info (shift^[i] w)
    simp only [← hw, Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rfl

/-- Mean mismatch suffices for flags and for proper point dimensions. -/
theorem scalar_gauge (b : M × A) (π : W → Paths M A) (law : MeasurePreserving π ν (marked p))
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
    (rigid : ∀ x : U, L x = info → ∃ t : ℝ, x = t • tr)
    (different : h * total tr ≠ level q θ * r * mean tr)
    (coord : ∀ i, ∀ᵐ w ∂ν, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |v n (π w) i - n * a i - addUp shift (L (u i)) w n| ≤ B)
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
            Measure.mkMetric (binaryGauge (level q θ) c) X = 0 :=
  scalar_inclusive b π law pos ht paid data g rate u mean total tr L info shift past
    act diff iy external agrees fixed rigid (.inl different) coord signal

end Critical.Selected
