import StoppedPredictions
import Mathlib.Topology.Algebra.MulAction
import StoppedProducts
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! ### StopCompact -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory


variable {B Z : Type*} [TopologicalSpace B] [MetricSpace Z] [SMul B Z]
    [ContinuousSMul B Z] {K : Set Z}

def long (K : Set Z) (r : ℝ) := {b : B | ∃ x ∈ K, ∃ y ∈ K, r < dist (b • x) (b • y)}

lemma long_open (K : Set Z) (r : ℝ) : IsOpen (long (B := B) K r) := by
  rw [isOpen_iff_forall_mem_open]
  rintro b ⟨x,hx,y,hy,h⟩
  refine ⟨{a : B | r < dist (a • x) (a • y)},?_,?_,h⟩
  · exact fun a ha ↦ ⟨x,hx,y,hy,ha⟩
  exact isOpen_lt continuous_const
    ((continuous_id.smul continuous_const).dist (continuous_id.smul continuous_const))

def carries (K : Set Z) := {u : B × Z | ∃ x ∈ K, u.1 • x = u.2}

lemma support_closed (hK : IsCompact K) : IsClosed (carries (B := B) K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let E := {u : (B × Z) × K | u.1.1 • u.2.val = u.1.2}
  have hE : IsClosed E := isClosed_eq
    (continuous_fst.fst.smul (continuous_subtype_val.comp continuous_snd)) continuous_fst.snd
  have he : carries (B := B) K = Prod.fst '' E := by
    ext u
    exact ⟨fun ⟨z,hz,h⟩ ↦ ⟨(u,⟨z,hz⟩),h,rfl⟩,fun ⟨⟨b,z⟩,h,hh⟩ ↦ by
      subst u
      exact ⟨z.val,z.property,h⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace E hE

end FlagRecovery.Stopped
end

/-! ### StopGeometry -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost FlagRecovery.Polygon

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [StandardBorelSpace Z] [Nonempty Z]

variable {T : Ω → Ω} {p : Measure A} [IsProbabilityMeasure p]


variable [Monoid B] [MeasurableMul₂ B] [MulAction B Z] [MeasurableSMul₂ B Z]
    [TopologicalSpace B] [BorelSpace B]
    [MetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z] [ContinuousSMul B Z]
    {K : Set Z} {L : A → B}

/-- Diameter sums of actual products control conditional disagreement.
No separation or pointwise rate of contraction is required. The test
uses the strict inequality for the diameter and includes equality
in agreement. -/
theorem compact_bound (D : Record μ v T a)
    (hi : (μ.map fun w ↦ (a w,T w)) = p.prod μ)
    (hg : Measurable g) (hL : Measurable L)
    (he : ∀ᵐ w ∂μ, g w = L (a w) • g (T w)) (hd : excess μ v a g ≠ ∞)
    (hK : IsCompact K) (hk : ∀ᵐ w ∂μ, g w ∈ K)
    (r : ℝ) {R : ℝ≥0∞} (hR : R ≠ ∞)
    (hw : ∀ n : ℕ, ∑ i ∈ Finset.range n, μ ((word T a L i) ⁻¹' long K r) ≤ R)
    (k : ℕ) (hk' : 0 < k) :
    log k + tariff k / k ≤ (excess μ v a g).toReal * R.toReal + tariff k *
      (dispersion μ v g (event {u : Y × (Z × Z) | dist u.2.1 u.2.2 ≤ r})).toReal := by
  have hs : MeasurableSet (long (B := B) K r) := (long_open _ _).measurableSet
  have he' : MeasurableSet {u : Y × (Z × Z) | dist u.2.1 u.2.2 ≤ r} :=
    measurableSet_le (measurable_snd.fst.dist measurable_snd.snd) measurable_const
  refine screen D hi hg hL he hd (support_closed hK).measurableSet hk he' hs ?_ hR hw k hk'
  intro b hb _ x hx u hu
  exact le_of_not_gt fun h ↦ hb ⟨x,hx,u,hu,h⟩

end FlagRecovery.Stopped
end

/-! ### StopWidth -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory


variable {B Z : Type*} [MeasurableSpace B] [TopologicalSpace B] [BorelSpace B]
    [MetricSpace Z] [SMul B Z] [ContinuousSMul B Z] {K : Set Z}

def width (K : Set Z) (b : B) := Metric.diam ((fun z ↦ b • z) '' K)

omit [MeasurableSpace B] [BorelSpace B] in
lemma le_width (hK : IsCompact K) (b : B) {x z : Z} (hx : x ∈ K) (hz : z ∈ K) :
    dist (b • x) (b • z) ≤ width K b :=
  Metric.dist_le_diam_of_mem (hK.image (continuous_const.smul continuous_id)).isBounded
    ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩

omit [MeasurableSpace B] [BorelSpace B] in
lemma above (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r) :
    (width (B := B) K ⁻¹' Ioi r) = long K r := by
  ext b
  change r < width K b ↔ _
  constructor
  · intro h
    by_contra hn
    apply not_le_of_gt h
    refine Metric.diam_le_of_forall_dist_le hr ?_
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩
    exact le_of_not_gt fun he ↦ hn ⟨x,hx,z,hz,he⟩
  rintro ⟨x,hx,z,hz,h⟩
  exact h.trans_le (le_width hK b hx hz)

lemma measurable_width (hK : IsCompact K) : Measurable (width (B := B) K) := by
  apply measurable_of_Ioi
  intro r
  by_cases hr : 0 ≤ r
  · rw [above hK hr]
    exact (long_open _ _).measurableSet
  have he : (width (B := B) K ⁻¹' Ioi r) = univ :=
    eq_univ_iff_forall.mpr fun _ ↦ (lt_of_not_ge hr).trans_le Metric.diam_nonneg
  rw [he]
  exact MeasurableSet.univ

end FlagRecovery.Stopped
end
