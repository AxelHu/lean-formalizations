import SpectralRigidity
import FlagGauge
import BudgetRange

/-! The entropy range alone selects the dimension and a positive gauge
coefficient. The output is the limiting flag in the chosen metric. -/
noncomputable section
open MeasureTheory Measure Filter Topology Set
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
open Critical.Returns
namespace Critical.Selected.Spectral
variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [Nonempty A] [StandardBorelSpace A] [Countable A]
    {p : Measure (M × A)} [IsProbabilityMeasure p]
    {d : ℕ} {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {π : W → Paths M A} {shift : W ≃ᵐ W} {past : Past W}
    {I G : Type} [Group G] {sgn : I → G} {g : M × A → I}
    [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]
    [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
    {l : Fin d → ℝ} {absDet : M × A → ℝ} {h : ℝ}
variable {m : ℕ} {K : Cuts d} {R E : Type*}
    [MetricSpace R] [MeasurableSpace R] [BorelSpace R] [CompactSpace R]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

def flagReadings (S : FlagSetup p K R E) (n : ℕ) (y : Paths M A) :=
  S.a n (pastOf n pack y)

theorem flag_carrier (S : FlagSetup p K R E) (e : Fin m ≃ K.roots)
    (Z : Model p (flagReadings S) l absDet h ν π shift past)
    (D : Walk p (fun n x => flagReadings S n (unpack x)) g sgn)
    (clt : ReductiveInput d) (external : Principles ν)
    (sq : MemLp (surprise p) 2 p)
    (gap : StrictAnti l) (hp : 0 < h) (room : h ≤ ∑ i, (rootCost K.roots l ∘ e) i)
    (rate : ∀ i, ∀ᵐ y ∂marked p,
      Tendsto (fun n : ℕ => flagReadings S n y i / n) atTop (𝓝 (l i))) :
    ∃ (q : Fin m) (θ c : ℝ), θ ∈ Ioc (0:ℝ) 1 ∧ criticalPrice q θ (rootCost K.roots l ∘ e) = h ∧
      0 < c ∧ ∀ᵐ x ∂Critical.Selected.stream p.fst, ∃ Y : Set E, MeasurableSet Y ∧
        ((infinitePi (fun i => p.condKernel (x i))).map (S.output x)) Yᶜ = 0 ∧
        Measure.mkMetric (binaryGauge (level q θ) c) Y = 0 := by
  have pos (i : Fin m) : 0 < (rootCost K.roots l ∘ e) i :=
    sub_pos.mpr (gap (K.below (e i)))
  obtain ⟨q,θ,ht,paid⟩ := budget_exists pos hp room
  have ma (n : ℕ) : Measurable (flagReadings S n) :=
    (S.ma n).comp (measurable_pi_lambda _ fun i =>
      (measurable_pi_apply i.val).comp (packed p).measurable)
  obtain ⟨i₀,_⟩ := (ae_of_all p (fun _ => trivial)).exists
  obtain ⟨z,_,nz,_,_,endgame⟩ := S.flag_gauge e i₀ π Z.law gap hp ht paid rate
    Z.L Z.info shift past Z.act Z.diff Z.iy external (Z.rigid D clt sq ma) Z.forms Z.signal
  obtain ⟨c,hc,spare⟩ := positive_choice (pos (Tuple.sort (rootCost K.roots l ∘ e) q)) nz
  exact ⟨q,θ,c,ht,paid,hc,endgame c hc spare⟩

end Critical.Selected.Spectral
