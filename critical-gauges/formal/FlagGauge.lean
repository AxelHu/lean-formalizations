import FlagGeometry
import ScalarGauge
import DiagonalPrices

/-! Conditional gauge and sharp peak for partial flags. No distinctness
of the root gaps is needed. -/
noncomputable section
open MeasureTheory Measure Filter Topology Set
open FlagRecovery.Barrier.Passage
open InnerProductSpace FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected
namespace FlagSetup

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A] [Nonempty A]
    [Countable A] [StandardBorelSpace A] {p : Measure (M × A)} [IsProbabilityMeasure p]
    {E R W : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace R] [MetricSpace R] [BorelSpace R] [CompactSpace R]
    [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {d m : ℕ} {K : Cuts d} (S : FlagSetup p K R E) (e : Fin m ≃ K.roots)

def edges (i : Fin m) : Fin d → ℝ := axis (e i).val.2 - axis (e i).val.1

theorem leg (l : Fin d → ℝ) (i : Fin m) :
    diagonalMean l (edges e i) = rootCost K.roots l (e i) := by
  rw [edges,map_sub,axis_price,axis_price]
  rfl

theorem flag_gauge (b : M × A) (π : W → Paths M A) (law : MeasurePreserving π ν (marked p))
    {l : Fin d → ℝ} (gap : StrictAnti l) {q : Fin m} {θ h : ℝ} (hp : 0 < h)
    (ht : θ ∈ Ioc (0:ℝ) 1) (paid : criticalPrice q θ (rootCost K.roots l ∘ e) = h)
    (rate : ∀ i, ∀ᵐ y ∂marked p,
      Tendsto (fun n : ℕ => S.a n (pastOf n pack y) i / n) atTop (𝓝 (l i)))
    (L : (Fin d → ℝ) →ₗ[ℝ] Lp ℝ 2 ν) (info : Lp ℝ 2 ν)
    (shift : W ≃ᵐ W) (past : Past W) (act : PastAction ν shift past)
    (diff : ∀ z, Tick past shift (L z)) (iy : Tick past shift info)
    (external : Principles ν)
    (rigid : ∀ x, L x = info → ∃ t : ℝ, x = t • (1 : Fin d → ℝ))
    (coord : ∀ z, ∀ᵐ w ∂ν, ∃ C : ℝ, ∀ n : ℕ,
      |diagonalMean (S.a n (pastOf n pack (π w))) z -
        n * diagonalMean l z - addUp shift (L z) w n| ≤ C)
    (signal : ∀ᵐ w ∂ν, ∀ n : ℕ,
      -Real.log ((p.condKernel ((π w).1 n)).real {(π w).2 n}) - h = info (shift^[n] w)) :
    let prices := centeredPrice (modelMap L info) (modelInfo L info) ∘ priceForm q θ (edges e)
    ∃ z ∈ convexHull ℝ (prices '' {σ ∈ univ | pay q θ (rootCost K.roots l ∘ e) σ = h}), 0 < ‖z‖ ∧
      (∀ u ∈ convexHull ℝ (prices '' {σ ∈ univ | pay q θ (rootCost K.roots l ∘ e) σ = h}), ‖z‖ ≤ ‖u‖) ∧
      (∀ᵐ y ∂marked p, limsup (fun n => (criticalPrice q θ (S.sides e n y) -
        observed p n y) / iteratedScale n) atTop = ‖z‖) ∧
      ∀ c : ℝ, 0 < c → c * Real.sqrt ((lastSide q (rootCost K.roots l ∘ e)) / Real.log 2) < ‖z‖ / Real.log 2 →
        ∀ᵐ m ∂stream p.fst, ∃ X : Set E, MeasurableSet X ∧
          ((infinitePi (fun i => p.condKernel (m i))).map (S.output m)) Xᶜ = 0 ∧
            Measure.mkMetric (binaryGauge (level q θ) c) X = 0 := by
  have pos (i : Fin m) : 0 < (rootCost K.roots l ∘ e) i :=
    sub_pos.mpr (gap (K.below (e i)))
  have pd : 0 < d := Nat.zero_lt_of_lt (e q).val.1.isLt
  apply scalar_gauge b π law pos ht paid (S.data e) (S.geometry e q) _
    (edges e) (diagonalMean l) (diagonalMean 1) 1 L info shift past act diff iy external
    (r := 0) (funext (leg e l)) _ rigid _ _ signal
  · intro i
    filter_upwards [rate (e i).val.2,rate (e i).val.1] with y h₁ h₂
    simpa only [sides,Function.comp_apply,rootCost,sub_div] using h₁.sub h₂
  · intro i
    rw [leg]
    exact sub_self 1
  · rw [trace_total,mul_zero,zero_mul]
    exact (mul_pos hp (Nat.cast_pos.mpr pd)).ne'
  · intro i
    filter_upwards [coord (edges e i)] with w hw
    obtain ⟨C,hC⟩ := hw
    refine ⟨C,Eventually.of_forall fun n => ?_⟩
    specialize hC n
    rw [leg,leg] at hC
    exact hC

end FlagSetup
end Critical.Selected
