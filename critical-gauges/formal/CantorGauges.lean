import JetMain
import RationalExample

/-! Fixed-system form of Section 25. The gauge coefficient and the
source carrier work for all readings simultaneously. The only external
antecedent below is used for the exact-dimensionality part. -/
noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff
open Critical.Selected
namespace Critical.Cantor.Jets
open Walk Quad Fibre Tree Critical.Fine Projection

def GaugeImage (μ : Measure Point) (b : ℝ) (Y : Set Point) (g : Point → ℝ) :=
  MeasurableSet (g '' Y) ∧ μ.map g (g '' Y)ᶜ = 0 ∧
    Measure.mkMetric (binaryGauge 1 b) (g '' Y) = 0

def GaugeFamily (K : Set Point) (μ : Measure Point) :=
  ∃ b > 0, ∃ Y ⊆ K, MeasurableSet Y ∧ μ Yᶜ = 0 ∧
    Measure.mkMetric (binaryGauge 1 b) Y = 0 ∧
    (∀ g : Point → ℝ, (∀ x ∈ K, ContDiffAt ℝ 1 g x) → GaugeImage μ b Y g) ∧
    (∀ g : Point → ℝ, AnalyticReading K g → GaugeImage μ b Y g) ∧
    (∀ z : Point, GaugeImage μ b Y (distance z)) ∧
    (∀ (g : Point → ℝ) (L : NNReal), LipschitzOnWith L g K → GaugeImage μ b Y g)

theorem gauge_family {K : Set Point} {p : ℝ} (k : Attractor K) (a : Range p)
    (rates : EqualRates K (source k a) p) : GaugeFamily K (source k a) := by
  obtain ⟨b,pb,Y,sub,my,fy,null,all⟩ := common_gauge k a rates
  have smooth (g : Point → ℝ) (h : ∀ x ∈ K, ContDiffAt ℝ 1 g x) :
      GaugeImage (source k a) b Y g := by
    have loc : LocallyLipschitzOn K g := by
      intro x hx
      obtain ⟨c,s,hs,r⟩ := (h x hx).exists_lipschitzOnWith
      exact ⟨c,s,mem_nhdsWithin_of_mem_nhds hs,r⟩
    obtain ⟨L,hl⟩ := loc.exists_lipschitzOnWith_of_compact k.compact
    exact all g L hl
  refine ⟨b,pb,Y,sub,my,fy,null,smooth,?_,fun z => all _ _ (distance_lip z).lipschitzOnWith,
    all⟩
  rintro g ⟨U,_,incl,analytic,_⟩
  exact smooth g fun x hx => (analytic x (incl hx)).contDiffAt

theorem fixed_gauges :
    ∃ (K : Set Point) (k : Attractor K) (p : ℝ) (a : Range p),
      (∀ Y : Set Point, Attractor Y → Y = K) ∧
      Disjoint (left '' K) (right '' K) ∧
      (20764864052/10^11 < p ∧ p < 20764864061/10^11) ∧
      (∀ q : ℝ, CriticalRate q ↔ q = p) ∧
      (∀ q : ℝ, PathCritical K k q ↔ q = p) ∧
      IsProbabilityMeasure (source k a) ∧ EqualRates K (source k a) p ∧
      Inputs matrices Projection.offset (code k) p a.1 a.lt ∧
      GaugeFamily K (source k a) ∧
      (∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧
        ∀ z : Point, ObservedLaw K (source k a) c C β (distance z)) ∧
      (ExternalAtCriticality → AllReadings K (source k a)) := by
  obtain ⟨K,k,p,a,uniq,sep,br,crit,path,prob,rates,inp,_,_,c,C,β,pc,pC,pβ,poly,dists⟩ :=
    rational_example
  refine ⟨K,k,p,a,uniq,sep,br,crit,path,prob,rates,inp,gauge_family k a rates,
    ⟨c,C,β,pc,pC,pβ,dists⟩,?_⟩
  intro external
  have bias := critical_iff.mp ((crit p).mpr rfl)
  have lin := linear_projections external k a rates
  have finish' (g : Point → ℝ) (h : ObservedLaw K (source k a) c C β g) :
      ReadingLaw K (source k a) c C β g := by
    obtain ⟨support,sing,inside,windows,estimate,dim⟩ := h
    exact ⟨dim external,sing,support,inside,windows,estimate⟩
  exact ⟨fun _ h => analytic_reading k bias lin h,
    fun _ d nf => smooth_reading k bias lin d nf,polynomial_readings k bias lin,
    c,C,β,pc,pC,pβ,fun g rep nc => finish' _ (poly g rep nc),fun z => finish' _ (dists z)⟩

end Critical.Cantor.Jets
