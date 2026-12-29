import DirectGauge

/-! The fixed rational system. Only the exact-dimensionality assertion
is conditional on the cited external linear projection theorem. -/
noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open Critical.Selected
namespace Critical.Cantor.Projection
open Walk Tree Quad Jets Fibre Critical.Fine

def ObservedLaw (K : Set Point) (μ : Measure Point) (c C β : ℝ) (g : Point → ℝ) :=
  (μ.map g).support = g '' K ∧ (μ.map g).MutuallySingular volume ∧
  (∀ᵐ y ∂μ.map g, y ∈ interior (μ.map g).support) ∧
  Intervals (g '' K) c ∧ Estimate K μ g C β ∧
  (ExternalAtCriticality → ExactOne (μ.map g))

theorem rational_example :
    ∃ (K : Set Point) (k : Attractor K) (p : ℝ) (a : Range p),
      (∀ Y : Set Point, Attractor Y → Y = K) ∧
      Disjoint (left '' K) (right '' K) ∧
      (20764864052/10^11 < p ∧ p < 20764864061/10^11) ∧
      (∀ q : ℝ, CriticalRate q ↔ q = p) ∧
      (∀ q : ℝ, PathCritical K k q ↔ q = p) ∧
      IsProbabilityMeasure (source k a) ∧ EqualRates K (source k a) p ∧
      Inputs matrices offset (code k) p a.1 a.lt ∧
      CommonGauge K (source k a) ∧
      (∃ b > 0, ∃ Y ⊆ K, MeasurableSet Y ∧ source k a Yᶜ = 0 ∧
        ∀ z : Point, MeasurableSet (distance z '' Y) ∧
          (source k a).map (distance z) (distance z '' Y)ᶜ = 0 ∧
            Measure.mkMetric (binaryGauge 1 b) (distance z '' Y) = 0) ∧
      ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧
        (∀ g : Point → ℝ, Rep g → (∃ x y, g x ≠ g y) → ObservedLaw K (source k a) c C β g) ∧
        ∀ z : Point, ObservedLaw K (source k a) c C β (distance z) := by
  obtain ⟨K,k,p,a,uniq,sep,br,crit,path,prob,rates,_,_,_,
    c,C,β,pc,pC,pβ,poly,dists⟩ := all_centres
  have gauge := common_gauge k a rates
  have extend (g : Point → ℝ) (img : ImageConclusion K (source k a) c C β g) :
      ObservedLaw K (source k a) c C β g := by
    obtain ⟨support,sing,inside,windows,estimate,dim⟩ := img
    exact ⟨support,sing,inside,windows,estimate,fun ext => dim (linear_projections ext k a rates)⟩
  exact ⟨K,k,p,a,uniq,sep,br,crit,path,prob,rates,verified k a rates,
    gauge,all_distances gauge,c,C,β,pc,pC,pβ,fun g rep nc => extend _ (poly g rep nc),
    fun z => extend _ (dists z)⟩

end Critical.Cantor.Projection
