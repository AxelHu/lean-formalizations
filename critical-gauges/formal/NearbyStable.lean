import NearbyExponent

/-! The stability theorem in the ordinary topology of the two
affine maps. The critical probability is unique and all coding
and reading statements refer to the original coordinates. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff ENNReal NNReal
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre Tree Critical.Fine

variable {z : Params}

variable {P : Set Params} {r : Raw}

structure Realization (r : Raw) where
  K : Set Point
  read : Tree.Stream → Point
  p : ℝ
  hp : Range p

def Realization.μ (a : Realization r) :=
  (binary a.p a.hp.1 a.hp.lt).map a.read

structure Physical (r : Raw) (a : Realization r) : Prop where
  bijective : ∀ i, Function.Bijective (r.1 i)
  euclidean : EuclideanContractions r.1
  contraction : ∀ i, ‖r.1 i‖ ≤ 62/100
  coding : Addresses r.1 r.2 a.read
  compact : IsCompact a.K
  coded : a.K = Set.range a.read
  equation : a.K = steps r false '' a.K ∪ steps r true '' a.K
  separation : Disjoint (steps r false '' a.K) (steps r true '' a.K)
  location : 1/8 < a.p ∧ a.p < 1/3
  critical : CriticalEntropy r.1 a.p a.hp.1 a.hp.lt
  unique : ∀ q, AtEntropy r q ↔ q = a.p
  probability : IsProbabilityMeasure a.μ
  gauge : CommonGauge a.K a.μ

def Qualitative {r : Raw} (a : Realization r) :=
  (∀ g : Point → ℝ, AnalyticReading a.K g →
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧ ReadingLaw a.K a.μ c M β g) ∧
  (∀ g : Point → ℝ, ContDiff ℝ ∞ g → (∀ x ∈ a.K, NonflatAt g x) →
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧ ReadingLaw a.K a.μ c M β g)

def UniformPolynomials {V : Set Raw} (a : ∀ r ∈ V, Realization r) :=
  ∀ N : ℕ, ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
    ∀ (r : Raw) (hr : r ∈ V), ∀ F : Polynomial3, F.totalDegree ≤ N →
      (∃ x y, value F x ≠ value F y) →
      ReadingLaw (a r hr).K (a r hr).μ c M β (value F)

def UniformDistances {V : Set Raw} (a : ∀ r ∈ V, Realization r) :=
  ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
    ∀ (r : Raw) (hr : r ∈ V), ∀ v : Point,
      ReadingLaw (a r hr).K (a r hr).μ c M β (distance v)

theorem Admissible.bijective (e : Admissible P r) (k : Small (normalized r)) (i : Bool) :
    Function.Bijective (r.1 i) := by
  have onto := e.regular.bijective.2
  constructor
  · intro x y t
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    rw [e.linear,e.linear] at t
    exact congrArg _ ((k.bijective i).1 (e.regular.bijective.1 t))
  intro x
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨v,rfl⟩ := (k.bijective i).2 u
  exact ⟨_,e.linear i v⟩

def realization (k : Small (normalized r)) : Realization r :=
  ⟨physicalSet k,physicalRead k,k.root.choose,k.root.choose_spec.2.2.1.1⟩

theorem realized (k : Small (normalized r)) :
    Balance (normalized r) (realization k).p := k.root.choose_spec.2.2.1

theorem measure_eq (k : Small (normalized r)) :
    (realization k).μ = (source k (realized k).1).map (restore r) :=
  physicalMeasure_eq k _

theorem physical (e : Admissible P r) (t : TightPair r) (k : Small (normalized r)) :
    Physical r (realization k) := by
  refine ⟨e.bijective k,t.euclidean,t.bound,e.coding k,physical_compact k,?_,
    e.physical_equation k,e.physical_disjoint k,bracketed k (realized k),
    (e.balance_iff k (realized k).1).mpr (realized k),e.unique k (realized k),
    physical_probability k (realized k).1,?_⟩
  · change restore r '' Set.range k.read = Set.range (restore r ∘ k.read)
    exact (Set.range_comp _ _).symm
  rw [measure_eq]
  exact common_gauge k (realized k) (map_lipschitz (frame r) (fixed r))

theorem qualitative (external : ExternalAtCriticality) (h : Patch P)
    (e : Admissible P r) (k : Small (normalized r)) : Qualitative (realization k) := by
  unfold Qualitative
  rw [measure_eq]
  exact ⟨fun _ g => analytic_reading external h e.inside k (realized k) (fixed r)
    e.regular.bijective.2 g,
    fun _ d nf => smooth_reading external h e.inside k (realized k) (fixed r)
      e.regular.bijective.2 d nf⟩

/-- The geometry, uniqueness at criticality and common enlarged gauge
are unconditional. Linear projections are invoked only for exact dimension. -/
theorem stable :
    ∃ V : Set Raw, IsOpen V ∧ original ∈ V ∧ ∃ a : ∀ r ∈ V, Realization r,
      (∀ (r : Raw) (hr : r ∈ V), Physical r (a r hr)) ∧
      (ExternalAtCriticality →
        (∀ (r : Raw) (hr : r ∈ V), Qualitative (a r hr)) ∧
          UniformPolynomials a ∧ UniformDistances a) := by
  obtain ⟨P,hp,h⟩ := patch_near
  obtain ⟨V,sub,op,mem⟩ := _root_.mem_nhds_iff.mp ((admissible hp).and tight_near)
  have e (r : Raw) (hr : r ∈ V) : Admissible P r := (sub hr).1
  have k (r : Raw) (hr : r ∈ V) : Small (normalized r) := h.small _ (e r hr).inside
  refine ⟨V,op,mem,fun r hr => realization (k r hr),
    fun r hr => physical (e r hr) (sub hr).2 (k r hr),?_⟩
  intro external
  refine ⟨fun r hr => qualitative external h (e r hr) (k r hr),?_,?_⟩
  · intro N
    obtain ⟨c,M,β,pc,pm,pb,all⟩ := h.polynomial_laws external N
    refine ⟨c,M,β,pc,pm,pb,?_⟩
    intro r hr F deg nc
    rw [measure_eq]
    exact all _ (e r hr).inside (k r hr) _ (realized _) _
      (e r hr).regular.bijective.2 (fixed r) F deg nc
  obtain ⟨c,M,β,pc,pm,pb,all⟩ := h.distance_laws external
  refine ⟨c,M,β,pc,pm,pb,?_⟩
  intro r hr v
  rw [measure_eq]
  exact all _ (e r hr).inside (k r hr) _ (realized _) _
    (e r hr).regular.bijective.2 (fixed r) v

end Critical.Cantor.Near
end
