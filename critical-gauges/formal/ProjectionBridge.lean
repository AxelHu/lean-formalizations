import ProjectionEuclidean
import ProjectionSymbolic
import ReadingCentres

/-!
## Interface with the linear projection theorem

`ExternalAtCriticality` is the one external hypothesis, a specialization of
Bárány, Käenmäki and Kolossváry, *Projections of self-affine sets onto lines*,
arXiv:2607.14740, Theorem 1.1. We take two symbols, dimension three and
entropy equal to the negative of the first Lyapunov exponent (thus
Lyapunov dimension one). A nonzero real linear functional identifies
a line projection with its image up to a constant scale. The operator
norm for the exponent may be taken in any fixed equivalent norm.

All requirements of this version are checked separately for the rational
pair. The separation requirement below is stronger than exponential
separation along infinitely many levels. A forward-invariant finite union
is ruled out even without assuming equality of its images with the union.
-/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
namespace Critical.Cantor.Projection
open Walk Tree Quad Jets Fibre Critical.Fine

structure Inputs (L : System) (t : Bool → Point) (codingMap : Stream → Point)
    (p : ℝ) (hp : 0 < p) (pp : p < 1) : Prop where
  invertible : ∀ i, Function.Bijective (L i)
  contractive : EuclideanContractions L
  coding : Addresses L t codingMap
  gap : ExponentialSeparation L t
  powers : GeneralPosition L
  entropy : CriticalEntropy L p hp pp

def ExternalAtCriticality : Prop :=
  ∀ (L : System) (t : Bool → Point) (codingMap : Stream → Point)
    (p : ℝ) (hp : 0 < p) (pp : p < 1), Inputs L t codingMap p hp pp →
      LinearInput ((binary p hp pp).map codingMap)

variable {K : Set Point} {p : ℝ}

theorem verified (k : Attractor K) (hp : Range p) (rates : EqualRates K (source k hp) p) :
    Inputs matrices offset (code k) p hp.1 hp.lt :=
  ⟨matrices_invertible,concrete_euclidean,addresses k,separated k,
    concrete_general,symbolic_rate k hp rates⟩

theorem linear_projections (external : ExternalAtCriticality)
    (k : Attractor K) (hp : Range p) (rates : EqualRates K (source k hp) p) :
    LinearInput (source k hp) :=
  external matrices offset (code k) p hp.1 hp.lt (verified k hp rates)

def ReadingLaw (K : Set Point) (μ : Measure Point) (c C β : ℝ) (g : Point → ℝ) :=
  ExactOne (μ.map g) ∧ (μ.map g).MutuallySingular volume ∧
  (μ.map g).support = g '' K ∧
  (∀ᵐ y ∂μ.map g, y ∈ interior (μ.map g).support) ∧
  Intervals (g '' K) c ∧ Estimate K μ g C β

theorem finish {μ : Measure Point} {c C β : ℝ} {g : Point → ℝ}
    (lin : LinearInput μ) (img : ImageConclusion K μ c C β g) : ReadingLaw K μ c C β g := by
  obtain ⟨support,sing,inside,windows,estimate,dim⟩ := img
  exact ⟨dim lin,sing,support,inside,windows,estimate⟩

/-- The only input is the general external theorem above. In particular
there is no geometric, spectral or linear-projection hypothesis left
to check on the fixed example. -/
theorem critical_readings (external : ExternalAtCriticality) :
    ∃ (K : Set Point) (k : Attractor K) (p : ℝ) (a : Range p),
      (∀ Y : Set Point, Attractor Y → Y = K) ∧
      Disjoint (left '' K) (right '' K) ∧
      (20764864052/10^11 < p ∧ p < 20764864061/10^11) ∧
      (∀ q : ℝ, CriticalRate q ↔ q = p) ∧
      (∀ q : ℝ, PathCritical K k q ↔ q = p) ∧
      IsProbabilityMeasure (source k a) ∧ EqualRates K (source k a) p ∧
      Inputs matrices offset (code k) p a.1 a.lt ∧
      Waiting K (source k a) p ∧
      (MeasurableSet (carrier K p) ∧ carrier K p ⊆ K ∧
        source k a (carrier K p)ᶜ = 0 ∧ μH[1] (carrier K p) = 0) ∧
      Simultaneous K p (source k a) ∧
      ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧
        (∀ g : Point → ℝ, Rep g → (∃ x y, g x ≠ g y) → ReadingLaw K (source k a) c C β g) ∧
        ∀ z : Point, ReadingLaw K (source k a) c C β (distance z) := by
  obtain ⟨K,k,p,a,uniq,sep,br,crit,path,prob,rates,wait,car,sing,
    c,C,β,pc,pC,pβ,poly,dists⟩ := all_centres
  have lin := linear_projections external k a rates
  exact ⟨K,k,p,a,uniq,sep,br,crit,path,prob,rates,verified k a rates,wait,car,sing,
    c,C,β,pc,pC,pβ,fun g rep nc => finish lin (poly g rep nc),
    fun z => finish lin (dists z)⟩

end Critical.Cantor.Projection
end
