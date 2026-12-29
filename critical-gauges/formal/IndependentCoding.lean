import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Real
import PassageFoundations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import BarrierEstimates
import FiniteGeometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! ### IndependentLetter -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Address

open MeasureTheory

variable {I : Type*} [MeasurableSpace I]

def prepend (i : I) (ω : ℕ → I) : ℕ → I
  | 0 => i
  | n+1 => ω n

theorem measurable_prepend :
    Measurable (fun a : I × (ℕ → I) => prepend a.1 a.2) := by
  apply measurable_pi_iff.mpr
  rintro (_|n)
  · exact measurable_fst
  · exact (measurable_pi_apply n).comp measurable_snd

abbrev iid (p : Measure I) := Measure.infinitePi (fun _ : ℕ => p)

def before (s : Finset ℕ) :=
  (s.erase 0).preimage Nat.succ Nat.succ_injective.injOn

theorem mem_before {s : Finset ℕ} {n : ℕ} : n ∈ before s ↔ n+1 ∈ s := by
  rw [before, mem_preimage, mem_erase]
  exact ⟨fun h => h.2, fun h => ⟨Nat.succ_ne_zero n,h⟩⟩

omit [MeasurableSpace I] in
theorem pre_box (s : Finset ℕ) (t : ℕ → Set I) :
    (fun a : I × (ℕ → I) => prepend a.1 a.2) ⁻¹' ((s : Set ℕ).pi t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ
        ((before s : Set ℕ).pi (fun i => t (i+1))) := by
  ext a
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, mem_coe, mem_before]
  constructor
  · intro h
    constructor
    · split
      · exact h 0 ‹_›
      · exact Set.mem_univ _
    · exact fun i hi => h (i+1) hi
  rintro ⟨h0,h⟩ (_|i) hi
  · rw [if_pos hi] at h0
    exact h0
  · exact h i hi

/-- The product law really is unchanged by prepending an independent letter. -/
theorem iid_prepend (p : Measure I) [IsProbabilityMeasure p] :
    (p.prod (iid p)).map (fun a : I × (ℕ → I) => prepend a.1 a.2) = iid p := by
  refine Measure.eq_infinitePi _ fun s t h => ?_
  rw [Measure.map_apply measurable_prepend
    (MeasurableSet.pi s.countable_toSet (fun i _ => h i)), pre_box, Measure.prod_prod]
  unfold iid
  rw [Measure.infinitePi_pi _ (fun i _ => h (i+1))]
  have prod : ∏ i ∈ before s, p (t (i+1)) = ∏ i ∈ s.erase 0, p (t i) := by
    refine prod_preimage Nat.succ (s.erase 0) Nat.succ_injective.injOn
      (fun i => p (t i)) ?_
    rintro (_|i) hi hn
    · exact False.elim ((mem_erase.mp hi).1 rfl)
    · exact False.elim (hn ⟨i,rfl⟩)
  rw [prod]
  split
  next h0 => exact mul_prod_erase s (fun i => p (t i)) h0
  next h0 => rw [measure_univ, one_mul, erase_eq_of_notMem h0]

end Address
end FlagRecovery.Barrier
end

/-! ### CodedStationary -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory
open scoped ENNReal
namespace Address

variable {I E : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace E] (p : Measure I) [IsProbabilityMeasure p]

theorem sum_weights : ∑ i, p.real {i} = 1 := by
  have hu : (∑ i, p {i}) = 1 := by
    simp
  unfold Measure.real
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top p _), hu, ENNReal.toReal_one]

/-- Stationarity of the law of the coded series, derived on the actual
    infinite product, with the first letter integrated out. -/
theorem invariant (π : (ℕ → I) → E) (f : I → E → E)
    (hπ : Measurable π) (hf : ∀ i, Measurable (f i))
    (rule : ∀ i ω, π (prepend i ω) = f i (π ω)) (L : Set E) (hL : MeasurableSet L) :
    ((iid p).map π).real L =
      ∑ i, p.real {i} * ((iid p).map π).real (f i ⁻¹' L) := by
  let A := π ⁻¹' L
  let b : I × (ℕ → I) → (ℕ → I) := fun a => prepend a.1 a.2
  have hA : MeasurableSet A := hπ hL
  have eq : iid p A = ∑ i, iid p (π ⁻¹' (f i ⁻¹' L)) * p {i} := by
    calc
      _ = ((p.prod (iid p)).map b) A := congrArg (fun μ : Measure (ℕ → I) => μ A)
        (iid_prepend p).symm
      _ = _ := by
        rw [Measure.map_apply measurable_prepend hA, Measure.prod_apply
          (measurable_prepend hA), lintegral_fintype]
        apply sum_congr rfl
        intro i _
        have h : Prod.mk i ⁻¹' (b ⁻¹' A) = π ⁻¹' (f i ⁻¹' L) := by
          ext ω
          simp only [A, b, Set.mem_preimage, rule]
        rw [h]
  rw [Measure.real, Measure.map_apply hπ hL]
  change (iid p A).toReal = _
  rw [eq, ENNReal.toReal_sum (fun i _ =>
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  apply sum_congr rfl
  intro i _
  rw [ENNReal.toReal_mul, Measure.real, Measure.real, Measure.map_apply hπ (hf i hL), mul_comm]

end Address
end FlagRecovery.Barrier
end

/-! ### CodedSeries -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Address

open MeasureTheory Filter Topology

variable {I E : Type*}

/-- Leftmost map first, applied to the truncation of the remaining letters. -/
def partialPoint [Zero E] (f : I → E → E) : ℕ → (ℕ → I) → E
  | 0 => fun _ => 0
  | n+1 => fun ω => f (ω 0) (partialPoint f n (fun i => ω (i+1)))

theorem measurable_partial [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Zero E] [MeasurableSpace E] {f : I → E → E} (hf : ∀ i, Measurable (f i)) (n : ℕ) :
    Measurable (partialPoint f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let tail : (ℕ → I) → ℕ → I := fun ω i => ω (i+1)
    have ht : Measurable tail := measurable_pi_iff.mpr fun i => measurable_pi_apply (i+1)
    intro L hL
    have split : partialPoint f (n+1) ⁻¹' L =
        ⋃ i : I, {ω : ℕ → I | ω 0 = i} ∩ tail ⁻¹' (partialPoint f n ⁻¹' (f i ⁻¹' L)) := by
      ext ω
      constructor
      · exact fun h => Set.mem_iUnion.mpr ⟨ω 0,rfl,h⟩
      · intro h
        obtain ⟨i,hi,hx⟩ := Set.mem_iUnion.mp h
        change ω 0 = i at hi
        subst i
        exact hx
    rw [split]
    apply MeasurableSet.iUnion
    intro i
    have atZero : Measurable (fun ω : ℕ → I => ω 0) := measurable_pi_apply _
    have zero : MeasurableSet {ω : ℕ → I | ω 0 = i} :=
      atZero (measurableSet_singleton i)
    exact zero.inter (ht (ih (hf i hL)))

variable [Fintype I] [NormedAddCommGroup E] {r : ℝ} {f : I → E → E}

def coded (f : I → E → E) (ω : ℕ → I) : E :=
  limUnder atTop (fun n => partialPoint f n ω)

theorem series_bound (hr : 0 ≤ r)
    (lip : ∀ i x y, dist (f i x) (f i y) ≤ r * dist x y) (n : ℕ) (ω : ℕ → I) :
    dist (partialPoint f n ω) (partialPoint f (n+1) ω) ≤
      (∑ i, dist 0 (f i 0)) * r^n := by
  induction n generalizing ω with
  | zero =>
    rw [pow_zero, mul_one]
    exact single_le_sum (f := fun i => dist 0 (f i 0))
      (fun _ _ => dist_nonneg) (mem_univ (ω 0))
  | succ n ih =>
    simp only [partialPoint]
    refine (lip _ _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (ih (fun i => ω (i+1))) hr).trans_eq
      (by rw [pow_succ]; ring)

variable [CompleteSpace E]

theorem series_limit (hr : 0 ≤ r) (hu : r < 1)
    (lip : ∀ i x y, dist (f i x) (f i y) ≤ r * dist x y) (ω : ℕ → I) :
    Tendsto (fun n => partialPoint f n ω) atTop (𝓝 (coded f ω)) := by
  apply tendsto_nhds_limUnder
  exact cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r _ hu (fun n => series_bound hr lip n ω))

theorem coding_rule (hr : 0 ≤ r) (hu : r < 1)
    (lip : ∀ i x y, dist (f i x) (f i y) ≤ r * dist x y)
    (hf : ∀ i, Continuous (f i)) (i : I) (ω : ℕ → I) :
    coded f (prepend i ω) = f i (coded f ω) := by
  have h₁ := (series_limit hr hu lip (prepend i ω)).comp (tendsto_add_atTop_nat 1)
  have h₂ := ((hf i).tendsto _).comp (series_limit hr hu lip ω)
  exact tendsto_nhds_unique h₁ h₂

theorem measurable_coded [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace E] [BorelSpace E] (hr : 0 ≤ r) (hu : r < 1)
    (lip : ∀ i x y, dist (f i x) (f i y) ≤ r * dist x y)
    (hf : ∀ i, Continuous (f i)) : Measurable (coded f) :=
  measurable_of_tendsto_metrizable (measurable_partial fun i => (hf i).measurable)
    (tendsto_pi_nhds.mpr (series_limit hr hu lip))

end Address
end FlagRecovery.Barrier
end

/-! ### AffineSeries -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Address

open MeasureTheory

variable {I E : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]

def affine (A : I → E →ₗ[ℝ] E) (b : I → E) (i : I) (x : E) := A i x + b i

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem affine_dist {A : I → E →ₗ[ℝ] E} (b : I → E) {r : ℝ}
    (small : ∀ i x, ‖A i x‖ ≤ r * ‖x‖) (i : I) (x y : E) :
    dist (affine A b i x) (affine A b i y) ≤ r * dist x y := by
  rw [affine, affine, dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact small i _

/-- From the infinite Bernoulli product and ordinary linear contraction
    to the stationarity equation, without a preassigned attractor. -/
theorem series_stationary (p : Measure I) [IsProbabilityMeasure p]
    {A : I → E →ₗ[ℝ] E} (b : I → E)
    {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (small : ∀ i x, ‖A i x‖ ≤ r * ‖x‖) :
    IsProbabilityMeasure ((iid p).map (coded (affine A b))) ∧
    ∀ L, MeasurableSet L →
      ((iid p).map (coded (affine A b))).real L =
        ∑ i, p.real {i} * ((iid p).map (coded (affine A b))).real (affine A b i ⁻¹' L) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hf (i : I) : Continuous (affine A b i) :=
    (A i).continuous_of_finiteDimensional.add continuous_const
  have lip := affine_dist b small
  have hπ := measurable_coded hr hu lip hf
  exact ⟨Measure.isProbabilityMeasure_map hπ.aemeasurable,
    invariant p _ _ hπ (fun i => (hf i).measurable) (coding_rule hr hu lip hf)⟩

/-- The singularity part of Theorem 1.1 in full rank with a fixed invertible
    observation equal to the identity. All translations are allowed. -/
theorem singular_series (p : Measure I) [IsProbabilityMeasure p]
    (hp : ∀ i, 0 < p.real {i}) (A : I → E →ₗ[ℝ] E)
    {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (small : ∀ i x, ‖A i x‖ ≤ r * ‖x‖)
    (hd : ∀ i, (A i).det ≠ 0)
    (hc : ∑ i, p.real {i} * (Real.log |(A i).det| - Real.log (p.real {i})) = 0)
    (hn : ∃ i, |(A i).det| ≠ p.real {i})
    (ν : Measure E) [ν.IsAddHaarMeasure] (b : I → E) :
    (iid p).map (coded (affine A b)) ⟂ₘ ν := by
  obtain ⟨hprob,hi⟩ := series_stationary p b hr hu small
  exact Row.singular_affine hp (sum_weights p) A b hd hc hn hi

end Address
end FlagRecovery.Barrier
end

/-! ### ZeroContent -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open MeasureTheory Measure Metric Filter Topology
open scoped ENNReal

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- A finite covering criterion. Small r-cost alone forces a small mesh for
    r positive, even if the source maps do not contract. -/
theorem hausdorff_zero {X : Set E} {r : ℕ} (hr : 0 < r) {a : ℕ → ℝ}
    (pos : ∀ n, 0 ≤ a n) (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ n, ∃ Y, X ⊆ Y ∧ Cost r Y ((a n)^r)) :
    hausdorffMeasure (r:ℝ) X = 0 := by
  choose Y sub cov using h
  choose J inst t contained bill using cov
  letI (n : ℕ) : Fintype (J n) := inst n
  let b := fun n => ENNReal.ofReal (a n)
  have lim : Tendsto b atTop (𝓝 0) := by
    simpa only [b, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ha
  have cap (n : ℕ) : ∑ j, ediam (t n j)^r ≤ (b n)^r := by
    simpa only [b, ENNReal.ofReal_pow (pos n)] using bill n
  have mesh (n : ℕ) (j : J n) : ediam (t n j) ≤ b n := by
    by_contra! bad
    apply (ENNReal.pow_lt_pow_left hr.ne' bad).not_ge
    exact (single_le_sum (f := fun k => ediam (t n k)^r)
      (fun _ _ => bot_le) (mem_univ j)).trans (cap n)
  refine le_antisymm ?_ bot_le
  apply (hausdorffMeasure_le_liminf_sum (r:ℝ) X b lim t
    (Eventually.of_forall mesh) (Eventually.of_forall fun n => (sub n).trans (contained n))).trans
  simp only [ENNReal.rpow_natCast]
  have ht : Tendsto (fun n => (b n)^r) atTop (𝓝 0) := by
    simpa only [b, ENNReal.ofReal_pow (pos _), zero_pow hr.ne', ENNReal.ofReal_zero]
      using ENNReal.tendsto_ofReal (ha.pow r)
  exact (liminf_le_liminf (Eventually.of_forall cap)).trans_eq ht.liminf_eq

end Passage
end FlagRecovery.Barrier
end

/-! ### CompactCarrier -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open MeasureTheory Measure Metric Filter Topology
open scoped ENNReal

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {r : ℕ}

/-- Simultaneously small cost and small discarded mass. -/
def Cheap (μ : Measure E) (r : ℕ) : Prop :=
  ∀ ε c : ℝ, 0 < ε → 0 < c → ∃ X : Set E,
    IsCompact X ∧ Cost r X c ∧ μ.real Xᶜ ≤ ε

/-- There is a compact null carrier after discarding any prescribed
    positive probability. No local finiteness of Hausdorff measure is used. -/
theorem Cheap.compact_null (h : Cheap μ r) (hr : 0 < r) {ε : ℝ} (he : 0 < ε) :
    ∃ X : Set E, IsCompact X ∧ hausdorffMeasure (r:ℝ) X = 0 ∧
      μ Xᶜ ≤ ENNReal.ofReal ε := by
  let a (n : ℕ) : ℝ := (1/2:ℝ)^n
  let e (n : ℕ) := (ε/2)*a n
  have pos (n) : 0 < a n := by unfold a; positivity
  have lim : Tendsto a atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  have ep (n) : 0 < e n := mul_pos (half_pos he) (pos _)
  choose X comp cov small using fun n => h (e n) ((a n)^r) (ep n) (pow_pos (pos n) _)
  refine ⟨⋂ n, X n,(comp 0).of_isClosed_subset (isClosed_iInter fun n =>
    (comp n).isClosed) (Set.iInter_subset X 0),?_,?_⟩
  · exact hausdorff_zero hr (fun n => (pos n).le) lim
      (fun n => ⟨X n,Set.iInter_subset X n,cov n⟩)
  have sum : Summable e :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have eq : ∑' n, e n = ε := by
    unfold e a
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  rw [Set.compl_iInter]
  apply (measure_iUnion_le _).trans
  calc
    _ ≤ ∑' n, ENNReal.ofReal (e n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      exact (ENNReal.ofReal_toReal (measure_ne_top μ (X n)ᶜ)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (small n))
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (ep n).le) sum,eq]

theorem Cheap.carrier (h : Cheap μ r) (hr : 0 < r) :
    ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧
      μ (⋃ j, X j)ᶜ = 0 ∧ hausdorffMeasure (r:ℝ) (⋃ j, X j) = 0 := by
  let a (n : ℕ) : ℝ := (1/2:ℝ)^n
  have lim : Tendsto a atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  choose X comp zero small using fun n => h.compact_null hr
    (show 0 < a n by unfold a; positivity)
  refine ⟨X,comp,le_antisymm ?_ bot_le,measure_iUnion_null zero⟩
  have lim' := ENNReal.tendsto_ofReal lim
  rw [ENNReal.ofReal_zero] at lim'
  exact ge_of_tendsto lim' (Eventually.of_forall fun n =>
    (measure_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion X n))).trans (small n))

end Passage
end FlagRecovery.Barrier
end

/-! ### CarrierImages -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open MeasureTheory Measure
open scoped NNReal ENNReal

variable {E F : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E} {r : ℕ}

omit [MetricSpace E] [BorelSpace E] in
theorem small_image {S : Set E} {d : ℝ} {f : E → F} (hf : Measurable f)
    (full : μ Sᶜ = 0) (zero : hausdorffMeasure d (f '' S) = 0) :
    μ.map f ⟂ₘ hausdorffMeasure d := by
  let U := toMeasurable (hausdorffMeasure d) (f '' S)
  have measurable : MeasurableSet U := measurableSet_toMeasurable _ _
  refine ⟨Uᶜ,measurable.compl,?_,?_⟩
  · rw [Measure.map_apply hf measurable.compl]
    refine measure_mono_null ?_ full
    intro x hx h
    exact hx (subset_toMeasurable _ _ (Set.mem_image_of_mem f h))
  rw [compl_compl]
  exact (measure_toMeasurable _).trans zero

theorem local_image {X : ℕ → Set E} (comp : ∀ n, IsCompact (X n))
    (null : hausdorffMeasure (r:ℝ) (⋃ n, X n) = 0)
    {f : E → F} (hf : LocallyLipschitz f) :
    hausdorffMeasure (r:ℝ) (f '' (⋃ n, X n)) = 0 := by
  rw [Set.image_iUnion]
  apply measure_iUnion_null
  intro n
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (comp n)
    hf.locallyLipschitzOn
  have z := measure_mono_null (Set.subset_iUnion X n) null
  exact le_antisymm ((hK.hausdorffMeasure_image_le (Nat.cast_nonneg r)).trans_eq
    (by rw [z,mul_zero])) bot_le

/-- Countably many Holder pieces on a full-measure set are enough. Neither
    a common constant nor measurability of the pieces is needed. -/
theorem holder_parts {X : Set E} (full : μ Xᶜ = 0)
    {d : ℝ} (hd : 0 ≤ d) {a : ℝ≥0} (ha : 0 < a)
    (null : hausdorffMeasure ((a:ℝ)*d) X = 0)
    {f : E → F} (hf : Measurable f) {U : ℕ → Set E}
    (parts : μ (⋃ n, U n)ᶜ = 0) (h : ∀ n, ∃ C, HolderOnWith C a f (U n)) :
    μ.map f ⟂ₘ hausdorffMeasure d := by
  apply small_image (S := X ∩ (⋃ n, U n)) hf
  · rw [Set.compl_inter]
    exact measure_union_null full parts
  rw [Set.inter_iUnion,Set.image_iUnion]
  apply measure_iUnion_null
  intro n
  obtain ⟨C,hC⟩ := h n
  have l := (hC.mono (Set.inter_subset_right (s := X))).hausdorffMeasure_image_le ha hd
  have z := measure_mono_null (Set.inter_subset_left (t := U n)) null
  exact le_antisymm (l.trans_eq (by rw [z,mul_zero])) bot_le

section Haar

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]

theorem volume_image {X : ℕ → Set E} (comp : ∀ n, IsCompact (X n))
    (full : μ (⋃ n, X n)ᶜ = 0) (null : hausdorffMeasure (r:ℝ) (⋃ n, X n) = 0)
    {f : E → W} (hf : LocallyLipschitz f) (dim : Module.finrank ℝ W = r)
    (ν : Measure W) [ν.IsAddHaarMeasure] : μ.map f ⟂ₘ ν := by
  have h := small_image hf.continuous.measurable full (local_image comp null hf)
  rw [← dim] at h
  exact h.mono_ac (Measure.AbsolutelyContinuous.refl _)
    (Measure.absolutelyContinuous_isAddHaarMeasure _ _)

end Haar

end Passage
end FlagRecovery.Barrier
end
