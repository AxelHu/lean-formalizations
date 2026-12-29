import ReadingSquare
import CriticalFinal

/-!
The rational pair at its unique critical probability. Existence,
singularity, support and the two quantitative estimates are absolute.
The final exact-dimension clause takes the external linear projection
input explicitly. No nonlinear projection theorem is assumed.
-/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
namespace Critical.Cantor.Fibre
open Tree Quad Walk Critical.Fine

def ImageConclusion (K : Set Point) (μ : Measure Point) (c C β : ℝ) (g : Point → ℝ) :=
  (μ.map g).support = g '' K ∧
  (μ.map g).MutuallySingular volume ∧
  (∀ᵐ y ∂μ.map g, y ∈ interior (μ.map g).support) ∧
  Intervals (g '' K) c ∧ Estimate K μ g C β ∧
  (LinearInput μ → ExactOne (μ.map g))

theorem image_conclusion {K : Set Point} {μ : Measure Point} {g : Point → ℝ}
    {c C β : ℝ} (fg : Measurable g) (sing : (μ.map g).MutuallySingular volume)
    (windows : Intervals (g '' K) c)
    (data : (μ.map g).support = g '' K ∧ Estimate K μ g C β)
    (dim : LinearInput μ → ExactOne (μ.map g)) :
    ImageConclusion K μ c C β g := by
  refine ⟨data.1,sing,?_,windows,data.2,dim⟩
  rw [data.1]
  exact (ae_map_iff fg.aemeasurable (p := fun y => y ∈ interior (g '' K))
    isOpen_interior.measurableSet).mpr data.2.2

/-- The same K, parameter, measure, carrier and constants work
simultaneously for every centre and every nonconstant quadratic. -/
theorem all_centres :
    ∃ (K : Set Point) (k : Attractor K) (p : ℝ) (a : Range p),
      (∀ Y : Set Point, Attractor Y → Y = K) ∧
      Disjoint (left '' K) (right '' K) ∧
      (20764864052/10^11 < p ∧ p < 20764864061/10^11) ∧
      (∀ q : ℝ, CriticalRate q ↔ q = p) ∧
      (∀ q : ℝ, PathCritical K k q ↔ q = p) ∧
      IsProbabilityMeasure (source k a) ∧ EqualRates K (source k a) p ∧
      Waiting K (source k a) p ∧
      (MeasurableSet (carrier K p) ∧ carrier K p ⊆ K ∧
        source k a (carrier K p)ᶜ = 0 ∧ μH[1] (carrier K p) = 0) ∧
      Simultaneous K p (source k a) ∧
      ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧
        (∀ g : Point → ℝ, Rep g → (∃ x y, g x ≠ g y) → ImageConclusion K (source k a) c C β g) ∧
        ∀ z : Point, ImageConclusion K (source k a) c C β (distance z) := by
  obtain ⟨K,k,p,a,uniq,sep,br,crit,path,_,prob,rates,wait,car,sing,
    ⟨c,pc,win,distwin⟩,C,β,pC,pβ,poly,distances⟩ := singular_critical
  refine ⟨K,k,p,a,uniq,sep,br,crit,path,prob,rates,wait,car,sing,c,C,β,pc,pC,pβ,?_,?_⟩
  · intro g rep nc
    exact image_conclusion rep.continuous.measurable (sing.2.2.2.1 g rep) (win g rep)
      (poly g rep nc) (fun lin => exact_quad k a lin rep nc)
  intro z
  exact image_conclusion (distance_continuous z).measurable (sing.2.2.2.2 z)
    (distwin z) (distances z) (fun lin => exact_distance k a lin z)

end Critical.Cantor.Fibre
end
