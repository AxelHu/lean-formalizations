import StrassenPrices
import EndpointPrice
import SharpASIP

/-! From a joint forward martingale model for the coordinates to
the optimal critical covering bounds. All trace and tied-price
arguments apply to the same model. -/
noncomputable section
open MeasureTheory Measure Filter Topology Set
open FlagRecovery.Barrier.Passage
open InnerProductSpace FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A] [Nonempty A]
    [Countable A] [StandardBorelSpace A] {p : Measure (M × A)} [IsProbabilityMeasure p]
    {E R W V : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace R] [TopologicalSpace R] [CompactSpace R] [FirstCountableTopology R]
    [MeasurableSpace W] {ν : Measure W} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ}

    [FiniteDimensional ℝ V] [MeasurableSpace V] [bV : BorelSpace V]
    {U : Type*} [AddCommGroup U] [Module ℝ U]

theorem action_inclusive (b : M × A) (π : W → Paths M A) (law : MeasurePreserving π ν (marked p))
    {a : Fin d → ℝ} (pos : ∀ i, 0 < a i) {q : Fin d} {θ h : ℝ}
    (ht : θ ∈ Ioc (0:ℝ) 1) (paid : criticalPrice q θ a = h)
    {v : ℕ → Paths M A → Fin d → ℝ} {f : (ℕ → M) → (ℕ → A) → E}
    (data : ∀ n, ∃ u : (Fin n → M × A) → Fin d → ℝ,
      Measurable u ∧ v n = u ∘ pastOf n pack)
    (g : Geometry p R v f)
    (rate : ∀ i, ∀ᵐ y ∂marked p, Tendsto (fun n : ℕ => v n y i / n) atTop (𝓝 (a i)))
    (u : Fin d → U) (mean total : U →ₗ[ℝ] ℝ) (tr : U)
    (L : U →ₗ[ℝ] V) (info : V) (inc : W → V) (shift : W ≃ᵐ W) (past : Past W)
    (forward : Forward ν inc shift past)
    (asip : Cuny ν V) (lil : GaussianStrassen V)
    {r : ℝ} (agrees : mean ∘ u = a) (fixed : ∀ i, total (u i) = r)
    (rigid : ∀ x : U, L x = info → ∃ t : ℝ, x = t • tr)
    (different : h * total tr ≠ level q θ * r * mean tr ∨
      ∀ t : ℝ, t * total tr = level q θ * r → L (t • tr) ≠ info)
    (coord : ∀ i, ∀ᵐ w ∂ν, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |v n (π w) i - n * a i - ⟪sums inc shift w n,L (u i)⟫_ℝ| ≤ B)
    (signal : ∀ᵐ w ∂ν, ∀ᶠ n : ℕ in atTop,
      observed p n (π w) - n * h = ⟪sums inc shift w n,info⟫_ℝ) :
    let prices := centeredPrice L info ∘ priceForm q θ u
    ∃ z ∈ convexHull ℝ (prices '' {σ ∈ univ | pay q θ a σ = h}), 0 < ‖z‖ ∧
      (∀ u ∈ convexHull ℝ (prices '' {σ ∈ univ | pay q θ a σ = h}), ‖z‖ ≤ ‖u‖) ∧
      (∀ᵐ y ∂marked p, limsup (fun n => (criticalPrice q θ (v n y) -
        observed p n y) / iteratedScale n) atTop = ‖z‖) ∧
      ∀ c : ℝ, 0 < c → c * Real.sqrt ((lastSide q a) / Real.log 2) < ‖z‖ / Real.log 2 →
        ∀ᵐ m ∂stream p.fst, ∃ X : Set E, MeasurableSet X ∧
          ((infinitePi (fun i => p.condKernel (m i))).map (f m)) Xᶜ = 0 ∧
            Measure.mkMetric (binaryGauge (level q θ) c) X = 0 := by
  let S (w : W) (n : ℕ) := (innerSL ℝ (sums inc shift w n)).toLinearMap
  apply marked_gauge b π law pos ht paid data g rate _ S
  · subst a
    exact endpoint_prices q θ u mean total tr L info fixed rigid different
  · intro z
    filter_upwards [forward.paths asip lil] with w hw
    exact strassen_prices hw z
  · intro σ
    filter_upwards [ae_all_iff.mpr coord,signal] with w hw sw
    exact price_error q θ u L info a h (fun n => v n (π w))
      (fun n => observed p n (π w)) (S w) hw sw σ

/-- Mean mismatch suffices for flags and for proper point dimensions. -/
theorem action_gauge (b : M × A) (π : W → Paths M A) (law : MeasurePreserving π ν (marked p))
    {a : Fin d → ℝ} (pos : ∀ i, 0 < a i) {q : Fin d} {θ h : ℝ}
    (ht : θ ∈ Ioc (0:ℝ) 1) (paid : criticalPrice q θ a = h)
    {v : ℕ → Paths M A → Fin d → ℝ} {f : (ℕ → M) → (ℕ → A) → E}
    (data : ∀ n, ∃ u : (Fin n → M × A) → Fin d → ℝ,
      Measurable u ∧ v n = u ∘ pastOf n pack)
    (g : Geometry p R v f)
    (rate : ∀ i, ∀ᵐ y ∂marked p, Tendsto (fun n : ℕ => v n y i / n) atTop (𝓝 (a i)))
    (u : Fin d → U) (mean total : U →ₗ[ℝ] ℝ) (tr : U)
    (L : U →ₗ[ℝ] V) (info : V) (inc : W → V) (shift : W ≃ᵐ W) (past : Past W)
    (forward : Forward ν inc shift past)
    (asip : Cuny ν V) (lil : GaussianStrassen V)
    {r : ℝ} (agrees : mean ∘ u = a) (fixed : ∀ i, total (u i) = r)
    (rigid : ∀ x : U, L x = info → ∃ t : ℝ, x = t • tr)
    (different : h * total tr ≠ level q θ * r * mean tr)
    (coord : ∀ i, ∀ᵐ w ∂ν, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |v n (π w) i - n * a i - ⟪sums inc shift w n,L (u i)⟫_ℝ| ≤ B)
    (signal : ∀ᵐ w ∂ν, ∀ᶠ n : ℕ in atTop,
      observed p n (π w) - n * h = ⟪sums inc shift w n,info⟫_ℝ) :
    let prices := centeredPrice L info ∘ priceForm q θ u
    ∃ z ∈ convexHull ℝ (prices '' {σ ∈ univ | pay q θ a σ = h}), 0 < ‖z‖ ∧
      (∀ u ∈ convexHull ℝ (prices '' {σ ∈ univ | pay q θ a σ = h}), ‖z‖ ≤ ‖u‖) ∧
      (∀ᵐ y ∂marked p, limsup (fun n => (criticalPrice q θ (v n y) -
        observed p n y) / iteratedScale n) atTop = ‖z‖) ∧
      ∀ c : ℝ, 0 < c → c * Real.sqrt ((lastSide q a) / Real.log 2) < ‖z‖ / Real.log 2 →
        ∀ᵐ m ∂stream p.fst, ∃ X : Set E, MeasurableSet X ∧
          ((infinitePi (fun i => p.condKernel (m i))).map (f m)) Xᶜ = 0 ∧
            Measure.mkMetric (binaryGauge (level q θ) c) X = 0 :=
  action_inclusive b π law pos ht paid data g rate u mean total tr L info inc shift past
    forward asip lil agrees fixed rigid (.inl different) coord signal

end Critical.Selected
