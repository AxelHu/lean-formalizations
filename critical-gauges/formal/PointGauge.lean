import AffineSetup
import DiagonalPrices
import ScalarGauge

/-! Sharp conditional carrier for affine series, now with the actual
finite-prefix operator products. The matrix probabilistic input is
kept separate from the translation moment and coding proof. -/
noncomputable section
open MeasureTheory Measure Filter Topology Set
open FlagRecovery.Barrier.Passage
open InnerProductSpace FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A] [Nonempty A]
    [Countable A] [StandardBorelSpace A] {p : Measure (M × A)} [IsProbabilityMeasure p]
    {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)] [MeasurableMul₂ (E →L[ℝ] E)]
    [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {d : ℕ}


theorem point_gauge (i₀ : M × A) (D : M × A → E →L[ℝ] E) (b : M × A → E)
    (rank : Module.finrank ℝ E = d) (inj : ∀ i, Function.Injective (D i)) (md : Measurable D)
    (mf : Measurable (fun y : (M × A) × E => D y.1 y.2 + b y.1))
    (int : Integrable (fun i => Real.log (1 + ‖b i‖)) p)
    (π : W → Paths M A) (law : MeasurePreserving π ν (marked p))
    {a : Fin d → ℝ} (pos : ∀ i, 0 < a i) {q : Fin d} {θ h : ℝ}
    (ht : θ ∈ Ioc (0:ℝ) 1) (paid : criticalPrice q θ a = h)
    (rate : ∀ i, ∀ᵐ y ∂marked p,
      Tendsto (fun n : ℕ => pointSides D n y i / n) atTop (𝓝 (a i)))
    (L : (Fin d → ℝ) →ₗ[ℝ] Lp ℝ 2 ν) (info : Lp ℝ 2 ν)
    (shift : W ≃ᵐ W) (past : Past W)
    (act : PastAction ν shift past)
    (diff : ∀ z, Tick past shift (L z)) (iy : Tick past shift info)
    (external : Principles ν)
    (rigid : ∀ x, L x = info → ∃ t : ℝ, x = t • (1 : Fin d → ℝ))
    (small : level q θ < d ∧ (∃ i j, a i ≠ a j) ∨ level q θ = d ∧ L 1 ≠ info)
    (coord : ∀ i, ∀ᵐ w ∂ν, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |pointSides D n (π w) i - n * a i - addUp shift (L (axis i)) w n| ≤ B)
    (signal : ∀ᵐ w ∂ν, ∀ n : ℕ,
      -Real.log ((p.condKernel ((π w).1 n)).real {(π w).2 n}) - h = info (shift^[n] w)) :
    ∃ X : (ℕ → M × A) → E, Measurable X ∧
      (∀ᵐ t ∂stream p, Tendsto (fun n => walkPoint D b n t) atTop (𝓝 (X t))) ∧
    let prices := centeredPrice (modelMap L info) (modelInfo L info) ∘ priceForm q θ axis
    ∃ z ∈ convexHull ℝ (prices '' {σ ∈ univ | pay q θ a σ = h}), 0 < ‖z‖ ∧
      (∀ u ∈ convexHull ℝ (prices '' {σ ∈ univ | pay q θ a σ = h}), ‖z‖ ≤ ‖u‖) ∧
      (∀ᵐ y ∂marked p, limsup (fun n => (criticalPrice q θ (pointSides (d := d) D n y) -
        observed p n y) / iteratedScale n) atTop = ‖z‖) ∧
      ∀ c : ℝ, 0 < c → c * Real.sqrt ((lastSide q a) / Real.log 2) < ‖z‖ / Real.log 2 →
        ∀ᵐ m ∂stream p.fst, ∃ Y : Set E, MeasurableSet Y ∧
          ((infinitePi (fun i => p.condKernel (m i))).map (fun a => X (pack (m,a)))) Yᶜ = 0 ∧
            Measure.mkMetric (binaryGauge (level q θ) c) Y = 0 := by
  have pd : 0 < d := Nat.zero_lt_of_lt q.isLt
  let first : Fin d := ⟨0,pd⟩
  haveI : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (rank.symm ▸ pd)
  have speed : ∀ᵐ x ∂stream p, Tendsto
      (fun n : ℕ => Real.log ‖FlagRecovery.Barrier.Passage.cylinder D (readWord x n)‖ / n)
        atTop (𝓝 (-(a first))) := by
    have back : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow M A ℕ)
        (stream p) (marked p) := ⟨(MeasurableEquiv.measurable _),rfl⟩
    filter_upwards [back.quasiMeasurePreserving.ae (rate first)] with x hy
    let y := (MeasurableEquiv.arrowProdEquivProdArrow M A ℕ) x
    apply hy.neg.congr
    intro n
    let T := slopes D n (pastOf n pack y)
    have eq : T.toLinearMap.singularValues 0 = ‖T‖ := by
      simpa only [singularProduct,Finset.prod_range_one] using one_volume T
    change -(-Real.log (T.toLinearMap.singularValues 0) / n) = Real.log ‖T‖ / n
    rw [eq,neg_div,neg_neg]
  obtain ⟨X,mx,lim,⟨g⟩⟩ := affine_setup D b i₀ rank pd inj mf int (neg_neg_of_pos (pos first)) speed
  refine ⟨X,mx,lim,?_⟩
  exact scalar_inclusive i₀ π law pos ht paid (point_data D rank inj md) g rate
    axis (diagonalMean a) (diagonalMean 1) 1 L info shift past act diff iy external
    (funext (axis_price a)) (axis_price 1) rigid (point_condition ht paid L info small) coord signal

end Critical.Selected
