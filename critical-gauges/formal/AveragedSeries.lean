import VisibleLabels
import IntegralCarrier
import WordExcursions

/-! ### ObservedSeries -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address
open scoped ENNReal

variable {I J E : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i})
    (v : I → J) (A : I → E →L[ℝ] E) (b : I → E)

def readPair (v : I → J) (A : I → E →L[ℝ] E) (b : I → E) (ω : ℕ → I) :=
  (v ∘ ω,coded (affine (fun i => (A i).toLinearMap) b) ω)

def jointSeries (p : Measure I) [IsProbabilityMeasure p] (v : I → J)
    (A : I → E →L[ℝ] E) (b : I → E) :=
  (iid p).map (readPair v A b)

theorem joint_stationary {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (small : ∀ i x, ‖A i x‖ ≤ a * ‖x‖) :
    IsProbabilityMeasure (jointSeries p v A b) ∧
      JointStationary (jointSeries p v A b) (law p hp) v A b := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let f := affine (fun i => (A i).toLinearMap) b
  have hf (i : I) : Continuous (f i) := (A i).continuous.add continuous_const
  have lip := affine_dist (A := fun i => (A i).toLinearMap) b small
  have read : Measurable (readPair v A b) := by
    refine Measurable.prodMk ?_ (measurable_coded ha ha' lip hf)
    exact measurable_pi_iff.mpr (fun j => (measurable_of_countable v).comp
      (measurable_pi_apply j))
  have move (i) : Measurable (letterPair v A b i) := by
    have first : Measurable (prepend (v i)) :=
      measurable_prepend.comp ((measurable_const (a := v i)).prodMk measurable_id)
    exact (first.comp measurable_fst).prodMk ((hf i).measurable.comp measurable_snd)
  have rule (i) (ω : ℕ → I) :
      readPair v A b (prepend i ω) = letterPair v A b i (readPair v A b ω) := by
    refine Prod.ext ?_ (coding_rule ha ha' lip hf i ω)
    funext n
    cases n <;> rfl
  exact ⟨Measure.isProbabilityMeasure_map read.aemeasurable,
    invariant p _ _ read move rule⟩

end Passage
end FlagRecovery.Barrier
end

/-! ### ObservedConclusion -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address
open scoped ENNReal

variable {I J E : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i})
    (v : I → J) (A : I → E →L[ℝ] E) (b : I → E)

variable [MeasurableSingletonClass J] {a t : ℝ} {r : ℕ}

/-- The input is an actual iid series. The gauge coefficient is chosen before b. -/
theorem marked_series (ha : 0 ≤ a) (ha' : a < 1) (small : ∀ i x, ‖A i x‖ ≤ a * ‖x‖)
    (hr : r+1 ≤ Module.finrank ℝ E) (ht : t ∈ Set.Ioc (0:ℝ) 1)
    (onto : ∀ i, Function.Surjective (A i)) (test : ObservedSavings (law p hp) v A r t) :
    ∃ c > 0, ∀ b : I → E, CommonNullSet (jointSeries p v A b) (r+t) c := by
  obtain ⟨c,pc,h⟩ := test.common hr ht onto
  refine ⟨c,pc,fun b => ?_⟩
  obtain ⟨prob,stat⟩ := joint_stationary p hp v A b ha ha' small
  exact h b _ stat

local instance jointSeries_finite : IsFiniteMeasure (jointSeries p v A b) := by
  unfold jointSeries
  infer_instance

variable [StandardBorelSpace E]

theorem conditional_series (ha : 0 ≤ a) (ha' : a < 1) (small : ∀ i x, ‖A i x‖ ≤ a * ‖x‖)
    (hr : r+1 ≤ Module.finrank ℝ E) (ht : t ∈ Set.Ioc (0:ℝ) 1)
    (onto : ∀ i, Function.Surjective (A i)) (test : ObservedSavings (law p hp) v A r t) :
    ∃ c > 0, ∀ b : I → E, ∀ᵐ ω ∂(jointSeries p v A b).fst,
      ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧
        (jointSeries p v A b).condKernel ω (⋃ j, X j)ᶜ = 0 ∧
        Measure.mkMetric (gauge (r+t) c) (⋃ j, X j) = 0 := by
  obtain ⟨c,pc,h⟩ := marked_series p hp v A ha ha' small hr ht onto test
  refine ⟨c,pc,fun b => ?_⟩
  haveI := (joint_stationary p hp v A b ha ha' small).1
  exact (h b).conditional

end Passage
end FlagRecovery.Barrier
end

/-! ### PrependNull -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address Filter Topology
open scoped ENNReal

variable {I : Type*}

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i}) {f : List I → ℝ}

theorem split_prepend (S : Set (ℕ → I)) (hS : MeasurableSet S) :
    (iid p).real S = ∑ i, p.real {i} * (iid p).real (prepend i ⁻¹' S) := by
  have k := invariant p id prepend measurable_id (fun i =>
    measurable_prepend.comp ((measurable_const (a := i)).prodMk measurable_id))
    (fun _ _ => rfl) S hS
  rwa [Measure.map_id] at k

include hp in
theorem ae_prepend (P : (ℕ → I) → Prop) (h : ∀ᵐ ω ∂iid p, P ω) (i : I) :
    ∀ᵐ ω ∂iid p, P (prepend i ω) := by
  let bad := {ω | ¬ P ω}
  let S := toMeasurable (iid p) bad
  have nul : iid p S = 0 := (measure_toMeasurable (μ := iid p) bad).trans (ae_iff.mp h)
  have z := split_prepend p S (measurableSet_toMeasurable _ _)
  have l : p.real {i} * (iid p).real (prepend i ⁻¹' S) ≤ (iid p).real S :=
    (single_le_sum (f := fun j => p.real {j} * (iid p).real (prepend j ⁻¹' S))
      (fun j _ => mul_nonneg (hp j).le measureReal_nonneg) (mem_univ i)).trans_eq z.symm
  have zero : (iid p).real (prepend i ⁻¹' S) ≤ 0 := by
    apply le_of_mul_le_mul_left _ (hp i)
    rw [mul_zero]
    exact l.trans_eq (by rw [Measure.real,nul,ENNReal.toReal_zero])
  have n := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm zero measureReal_nonneg)
  exact ae_iff.mpr (measure_mono_null (Set.preimage_mono (subset_toMeasurable _ bad)) n)

include hp in
theorem split_prepend_ae (S : Set (ℕ → I)) (hS : NullMeasurableSet S (iid p)) :
    (iid p).real S = ∑ i, p.real {i} * (iid p).real (prepend i ⁻¹' S) := by
  obtain ⟨S',m,e⟩ := hS
  have u : (iid p).real S = (iid p).real S' := congrArg ENNReal.toReal (measure_congr e)
  rw [u,split_prepend p S' m]
  refine sum_congr rfl (fun i _ => congrArg (p.real {i} * ·) ?_)
  apply congrArg ENNReal.toReal
  apply measure_congr
  exact (ae_prepend p hp (fun ω => S ω = S' ω) e i).mono (fun _ l => l.symm)

end Passage
end FlagRecovery.Barrier
end

/-! ### AverageLimit -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address Filter Topology
open scoped ENNReal

variable {I : Type*}

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i}) {f : List I → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : I → E →L[ℝ] E} (b : I → E)

def Converges (p : Measure I) [IsProbabilityMeasure p] (A : I → E →L[ℝ] E) (b : I → E) :=
  let f := affine (fun i => (A i).toLinearMap) b
  ∀ᵐ ω ∂iid p, Tendsto (fun n => partialPoint f n ω) atTop (𝓝 (coded f ω))

theorem average_limit [Nontrivial E] (inj : ∀ i, Function.Injective (A i))
    (negative : exponent (law p hp) A < 0) :
    Converges p A b := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨a,pa,ha,good⟩ := decaying_cylinders p hp inj negative
  let f := affine (fun i => (A i).toLinearMap) b
  let B := ∑ i, ‖b i‖
  have bound (i) : ‖b i‖ ≤ B :=
    single_le_sum (f := fun j => ‖b j‖) (fun _ _ => norm_nonneg _) (mem_univ i)
  have series : Summable fun n : ℕ => a^n * B :=
    (summable_geometric_of_lt_one pa.le ha).mul_right _
  filter_upwards [good] with ω decay
  let F := fun n => partialPoint f n ω
  have sum : Summable (fun n => dist (F n) (F (n+1))) := by
    refine Summable.of_norm_bounded_eventually series ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [decay] with n hn
    rw [Real.norm_of_nonneg dist_nonneg,dist_comm,dist_eq_norm]
    unfold F f
    rw [cylinder_increment]
    exact ((cylinder A _).le_opNorm _).trans (mul_le_mul hn (bound _) (norm_nonneg _)
      (pow_nonneg pa.le _))
  apply tendsto_nhds_limUnder
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ (fun n => le_rfl) sum)

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem coding_at {f : I → E → E} (hf : ∀ i, Continuous (f i)) {ω : ℕ → I}
    (lim : Tendsto (fun n => partialPoint f n ω) atTop (𝓝 (coded f ω))) (i : I) :
    coded f (prepend i ω) = f i (coded f ω) := by
  have h := ((hf i).tendsto _).comp lim
  refine Tendsto.limUnder_eq ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  exact h

end Passage
end FlagRecovery.Barrier
end

/-! ### InvariantAE -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address Filter Topology
open scoped ENNReal

variable {I : Type*}

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i}) {f : List I → ℝ}

include hp in
theorem invariant_ae {E : Type*} [MeasurableSpace E]
    (π : (ℕ → I) → E) (f : I → E → E)
    (hπ : AEMeasurable π (iid p)) (hf : ∀ i, Measurable (f i))
    (rule : ∀ i, ∀ᵐ ω ∂iid p, π (prepend i ω) = f i (π ω)) (L : Set E)
    (hL : MeasurableSet L) :
    ((iid p).map π).real L =
      ∑ i, p.real {i} * ((iid p).map π).real (f i ⁻¹' L) := by
  have e (X : Set E) (hX : MeasurableSet X) :
      ((iid p).map π).real X = (iid p).real (π ⁻¹' X) :=
    congrArg ENNReal.toReal (Measure.map_apply_of_aemeasurable hπ hX)
  rw [e L hL,split_prepend_ae p hp _ (hπ.nullMeasurable hL)]
  refine sum_congr rfl (fun i _ => congrArg (p.real {i} * ·) ?_)
  rw [e _ (hf _ hL)]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [rule i] with ω hω
  exact congrArg (fun x => x ∈ L) hω

end Passage
end FlagRecovery.Barrier
end

/-! ### StationaryLimit -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology MeasureTheory Measure Address
open scoped ENNReal

variable {I J E : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i})
    (v : I → J) (A : I → E →L[ℝ] E) (b : I → E)

theorem Converges.measurable (lim : Converges p A b) :
    AEMeasurable (coded (affine (fun i => (A i).toLinearMap) b)) (iid p) := by
  have hf (i : I) : Continuous (affine (fun i => (A i).toLinearMap) b i) :=
    (A i).continuous.add continuous_const
  exact aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (measurable_partial (fun i => (hf i).measurable) n).aemeasurable) lim

theorem Converges.stationary (lim : Converges p A b) :
    let μ := (iid p).map (coded (affine (fun i => (A i).toLinearMap) b))
    IsProbabilityMeasure μ ∧ Stationary μ (law p hp) A b := by
  have hf (i : I) : Continuous (affine (fun i => (A i).toLinearMap) b i) :=
    (A i).continuous.add continuous_const
  have read := lim.measurable p A b
  refine ⟨Measure.isProbabilityMeasure_map read,
    invariant_ae p hp _ _ read (fun i => (hf i).measurable) ?_⟩
  intro i
  filter_upwards [lim] with ω hω
  exact coding_at hf hω i

theorem Converges.joint (lim : Converges p A b) :
    IsProbabilityMeasure (jointSeries p v A b) ∧
      JointStationary (jointSeries p v A b) (law p hp) v A b := by
  have hf (i : I) : Continuous (affine (fun i => (A i).toLinearMap) b i) :=
    (A i).continuous.add continuous_const
  have marks : Measurable (fun ω : ℕ → I => v ∘ ω) :=
    measurable_pi_iff.mpr (fun j => (measurable_of_countable v).comp (measurable_pi_apply j))
  have read : AEMeasurable (readPair v A b) (iid p) :=
    marks.aemeasurable.prodMk (lim.measurable p A b)
  have move (i) : Measurable (letterPair v A b i) := by
    have first : Measurable (prepend (v i)) :=
      measurable_prepend.comp ((measurable_const (a := v i)).prodMk measurable_id)
    exact (first.comp measurable_fst).prodMk ((hf i).measurable.comp measurable_snd)
  refine ⟨Measure.isProbabilityMeasure_map read,invariant_ae p hp _ _ read move ?_⟩
  intro i
  filter_upwards [lim] with ω hω
  refine Prod.ext ?_ (coding_at hf hω i)
  funext n
  cases n <;> rfl

end Passage
end FlagRecovery.Barrier
end

/-! ### AverageConclusion -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address
open scoped ENNReal

variable {I J E : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i})
    (v : I → J) (A : I → E →L[ℝ] E) (b : I → E)

variable {t : ℝ} {r : ℕ}

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace E]
    [BorelSpace E] in
theorem inverse_letters (onto : ∀ i, Function.Surjective (A i)) (i) :
    Function.Injective (A i) :=
  (LinearMap.injective_iff_surjective (f := (A i).toLinearMap)).mpr (onto i)

theorem convergent_gauge (hr : r+1 ≤ Module.finrank ℝ E)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (onto : ∀ i, Function.Surjective (A i))
    (test : FractionalSavings (law p hp) A r t) :
    ∃ c > 0, ∀ b, Converges p A b →
      ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧
        ((iid p).map (coded (affine (fun i => (A i).toLinearMap) b))) (⋃ j, X j)ᶜ = 0 ∧
        Measure.mkMetric (gauge (r+t) c) (⋃ j, X j) = 0 := by
  obtain ⟨c,pc,h⟩ := test.uniform_carrier hr ht onto
  refine ⟨c,pc,fun b lim => ?_⟩
  obtain ⟨prob,stat⟩ := lim.stationary p hp A b
  exact h b _ stat

theorem average_gauge (hr : r+1 ≤ Module.finrank ℝ E)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (onto : ∀ i, Function.Surjective (A i))
    (neg : exponent (law p hp) A < 0)
    (test : FractionalSavings (law p hp) A r t) :
    ∃ c > 0, ∀ b, ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧
      ((iid p).map (coded (affine (fun i => (A i).toLinearMap) b))) (⋃ j, X j)ᶜ = 0 ∧
      Measure.mkMetric (gauge (r+t) c) (⋃ j, X j) = 0 := by
  haveI : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  obtain ⟨c,pc,h⟩ := convergent_gauge p hp A hr ht onto test
  exact ⟨c,pc,fun b => h b (average_limit p hp b (inverse_letters A onto) neg)⟩

variable [MeasurableSingletonClass J]

theorem convergent_marks (hr : r+1 ≤ Module.finrank ℝ E)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (onto : ∀ i, Function.Surjective (A i))
    (test : ObservedSavings (law p hp) v A r t) :
    ∃ c > 0, ∀ b, Converges p A b → CommonNullSet (jointSeries p v A b) (r+t) c := by
  obtain ⟨c,pc,h⟩ := test.common hr ht onto
  refine ⟨c,pc,fun b lim => ?_⟩
  obtain ⟨prob,stat⟩ := lim.joint p hp v A b
  exact h b _ stat

attribute [local instance] jointSeries_finite

theorem average_conditional [StandardBorelSpace E] (hr : r+1 ≤ Module.finrank ℝ E)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (onto : ∀ i, Function.Surjective (A i))
    (neg : exponent (law p hp) A < 0)
    (test : ObservedSavings (law p hp) v A r t) :
    ∃ c > 0, ∀ b, ∀ᵐ ω ∂(jointSeries p v A b).fst,
      ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧
        (jointSeries p v A b).condKernel ω (⋃ j, X j)ᶜ = 0 ∧
        Measure.mkMetric (gauge (r+t) c) (⋃ j, X j) = 0 := by
  haveI : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  obtain ⟨c,pc,h⟩ := convergent_marks p hp v A hr ht onto test
  refine ⟨c,pc,fun b => ?_⟩
  have lim := average_limit p hp b (inverse_letters A onto) neg
  haveI := (lim.joint p hp v A b).1
  exact (h b lim).conditional

end Passage
end FlagRecovery.Barrier
end
