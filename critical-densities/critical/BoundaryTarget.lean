import BoundaryPower
import BinaryLaw
import Mathlib.MeasureTheory.Measure.Support

/-! Uniform local intervals, the exact support, and quantitative
concentration in the interior of the support. -/

noncomputable section
namespace Critical.Cantor.Tree
open MeasureTheory Quad

variable {K : Set Point} {a : ℝ} {μ : Measure Point} [IsProbabilityMeasure μ]

theorem full (k : Attractor K) (b : Balanced K μ a) : μ Kᶜ = 0 := by
  rw [← measureReal_eq_zero_iff]
  have z := measureReal_add_measureReal_compl (μ := μ) k.compact.measurableSet
  rw [b.total,probReal_univ] at z
  linarith

omit [IsProbabilityMeasure μ] in
theorem charges (k : Attractor K) (b : Balanced K μ a) (ap : 0 < a)
    {U : Set Point} (h : IsOpen U) {x : Point} (hx : x ∈ K) (u : x ∈ U) :
    0 < μ U := by
  obtain ⟨w,s⟩ := k.inside h x ⟨hx,u⟩
  have m := b.path ap.le [] w
  rw [root,b.total,mul_one,List.nil_append] at m
  have p := (pow_pos ap _).trans_le m
  have nz : μ (cyl K w) ≠ 0 := by
    intro eq
    rw [Measure.real_def,eq,ENNReal.toReal_zero] at p
    exact (lt_irrefl _ p)
  exact (pos_of_ne_zero nz).trans_le (measure_mono (s.trans Set.inter_subset_right))

theorem exact_support (k : Attractor K) (b : Balanced K μ a) (ap : 0 < a)
    {g : Point → ℝ} (c : Continuous g) :
    (μ.map g).support = g '' K := by
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed (k.compact.image c).isClosed
    change μ.map g (g '' K)ᶜ = 0
    rw [Measure.map_apply c.measurable (k.compact.image c).isClosed.isOpen_compl.measurableSet]
    apply measure_mono_null _ (full k b)
    exact fun x hx hk => hx ⟨x,hk,rfl⟩
  · rw [Measure.support_eq_forall_isOpen]
    rintro _ ⟨x,hx,rfl⟩ U mem op
    rw [Measure.map_apply c.measurable op.measurableSet]
    exact charges k b ap (op.preimage c) hx mem

def Observations (K : Set Point) (μ : Measure Point) (C β : ℝ) :=
  (∀ g : Point → ℝ, Rep g → (∃ x y, g x ≠ g y) →
    (μ.map g).support = g '' K ∧ Estimate K μ g C β) ∧
  ∀ z : Point, (μ.map (distance z)).support = distance z '' K ∧
    Estimate K μ (distance z) C β

theorem uniform_observations (k : Attractor K) (ap : 0 < a) (au : a < 1) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      (∀ μ : Measure Point, IsProbabilityMeasure μ → Balanced K μ a →
        Observations K μ C β) ∧
      ∀ p : NNReal, ∀ hp : p ≤ 1, a ≤ (p:ℝ) → a ≤ 1-(p:ℝ) →
        IsProbabilityMeasure (bernoulli k p hp) ∧ Observations K (bernoulli k p hp) C β := by
  obtain ⟨C,β,pc,pb,t⟩ := boundary k ap au
  have both (ν : Measure Point) [prob : IsProbabilityMeasure ν] (b : Balanced K ν a) :
      Observations K ν C β := by
    obtain ⟨p,d⟩ := t ν prob b
    exact ⟨fun g f nc => ⟨exact_support k b ap f.continuous,p g f nc⟩,
      fun z => ⟨exact_support k b ap (distance_continuous z),d z⟩⟩
  refine ⟨C,β,pc,pb,fun ν pr b => @both ν pr b,?_⟩
  intro p hp lo hi
  have prob := bernoulli_prob k p hp
  exact ⟨prob,@both _ prob (bernoulli_balanced k p hp lo hi)⟩

/-- The fixed pair of affine maps. No hypotheses about the set, the
probability, slopes, intervals or separation are needed as inputs. -/
theorem example_quantitative :
    ∃ (K : Set Point) (k : Attractor K),
      (∀ Y : Set Point, Attractor Y → Y = K) ∧
      Disjoint (left '' K) (right '' K) ∧
      (∃ c : ℝ, 0 < c ∧ (∀ g : Point → ℝ, Rep g → Intervals (g '' K) c) ∧
        ∀ z : Point, Intervals (distance z '' K) c) ∧
      ∀ a : ℝ, 0 < a → a < 1 →
        ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
          (∀ μ : Measure Point, IsProbabilityMeasure μ → Balanced K μ a →
            Observations K μ C β) ∧
          ∀ p : NNReal, ∀ hp : p ≤ 1, a ≤ (p:ℝ) → a ≤ 1-(p:ℝ) →
            IsProbabilityMeasure (bernoulli k p hp) ∧ Observations K (bernoulli k p hp) C β :=
  ⟨dust,attractor,unique,attractor.separation,all_scales attractor,
    fun _ ap au => uniform_observations attractor ap au⟩

end Critical.Cantor.Tree
