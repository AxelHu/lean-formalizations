import LocalTest.Finite
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # Coarsening an arbitrary measurable channel and controlling KL divergence -/

noncomputable section
open Finset Real
namespace LocalTest

section Density

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace Relative

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem dominated {r : ℝ≥0} (hr : 0 < r) (h : r • μ ≤ ν) : μ ≪ ν := by
  intro s hs
  have hh := Measure.absolutelyContinuous_of_le h hs
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (ENNReal.coe_pos.mpr hr).ne'

theorem bounded {r : ℝ≥0} (hr : 0 < r) (h : r • μ ≤ ν) :
    ∀ᵐ z ∂ν, (μ.rnDeriv ν z).toReal ≤ 1 / (r:ℝ) := by
  filter_upwards [Measure.rnDeriv_le_one_of_le h,Measure.rnDeriv_smul_left μ ν r]
    with z hz he
  rw [he] at hz
  change r • (μ.rnDeriv ν z) ≤ (1:ℝ≥0∞) at hz
  have hh := ENNReal.toReal_mono ENNReal.one_ne_top hz
  rw [ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal,
    ENNReal.toReal_one,mul_comm] at hh
  exact (le_div_iff₀ (by exact_mod_cast hr : (0:ℝ) < r)).mpr hh

theorem integrable {r : ℝ≥0} (hr : 0 < r) (h : r • μ ≤ ν) :
    Integrable (fun z => klFun (μ.rnDeriv ν z).toReal) ν := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1/(r:ℝ))).exists_bound_of_continuousOn
    continuous_klFun.continuousOn
  apply (integrable_const C).mono'
  · exact (measurable_klFun.comp (μ.measurable_rnDeriv ν).ennreal_toReal).aestronglyMeasurable
  filter_upwards [bounded hr h] with z hz
  exact hC _ ⟨ENNReal.toReal_nonneg,hz⟩

theorem finite {r : ℝ≥0} (hr : 0 < r) (h : r • μ ≤ ν) : klDiv μ ν ≠ ∞ :=
  klDiv_ne_top (dominated hr h)
    ((integrable_klFun_rnDeriv_iff (dominated hr h)).mp (integrable hr h))

end Relative

end Density

section Jensen

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace Relative

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem one_event (h : μ ≪ ν)
    (hi : Integrable (fun z => klFun (μ.rnDeriv ν z).toReal) ν) (s : Set Ω) :
    μ.real s * (log (μ.real s) - log (ν.real s)) + ν.real s - μ.real s ≤
      ∫ z in s, klFun (μ.rnDeriv ν z).toReal ∂ν := by
  by_cases hn : ν s = 0
  · rw [setIntegral_measure_zero _ hn]
    simp [measureReal_def,hn,h hn]
  have hp : 0 < ν.real s := ENNReal.toReal_pos hn (measure_ne_top _ _)
  letI : NeZero (ν.restrict s) := ⟨fun e => hn (Measure.restrict_eq_zero.mp e)⟩
  have hj := convexOn_klFun.map_average_le (μ := ν.restrict s)
    (f := fun z => (μ.rnDeriv ν z).toReal) continuous_klFun.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
    Measure.integrable_toReal_rnDeriv.restrict hi.restrict
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    Measure.setIntegral_toReal_rnDeriv h s, ← div_eq_inv_mul, ← div_eq_inv_mul,
    le_div_iff₀ hp] at hj
  apply le_trans _ hj
  conv_rhs =>
    rw [mul_comm _ (ν.real s),klFun_apply,mul_sub,mul_add,mul_one,
      ← mul_assoc, mul_div_cancel₀ _ hp.ne']
  rcases (measureReal_nonneg (μ := μ) (s := s)).eq_or_lt with he | he
  · simp [← he]
  exact le_of_eq (by rw [log_div he.ne' hp.ne'])

end Relative

end Jensen

section Reading

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

structure Reading (Ω Y : Type*) [MeasurableSpace Ω] where
  out : Ω → Y
  measurable : ∀ y, MeasurableSet {z | out z = y}

namespace Reading

variable {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y] (R : Reading Ω Y)
    {μ ν : Measure Ω}

def part (y : Y) := {z | R.out z = y}

omit [Fintype Y] in
theorem disjoint (E : Finset Y) : (↑E : Set Y).PairwiseDisjoint R.part := by
  intro i _ j _ hn
  exact Set.disjoint_left.mpr (fun _ (hi : R.out _ = i) (hj : R.out _ = j) =>
    hn (hi.symm.trans hj))

omit [Fintype Y] in
theorem preimage (E : Finset Y) : (⋃ y ∈ E, R.part y) = {z | R.out z ∈ E} := by
  ext z
  simp [part]

omit [Fintype Y] in
theorem total [IsFiniteMeasure μ] (E : Finset Y) :
    ∑ y ∈ E, μ.real (R.part y) = μ.real {z | R.out z ∈ E} := by
  rw [← measureReal_biUnion_finset (R.disjoint E) (fun y _ => R.measurable y),R.preimage]

theorem norm [IsProbabilityMeasure μ] : ∑ y, μ.real (R.part y) = 1 := by
  rw [R.total]
  simp

/-- Data processing, including zero-probability cells. -/
theorem divergence_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ≥0} (hr : 0 < r) (h : r • μ ≤ ν) :
    divergence (fun y => μ.real (R.part y)) (fun y => ν.real (R.part y)) ≤
      (klDiv μ ν).toReal := by
  have hac := Relative.dominated hr h
  have hi := Relative.integrable hr h
  have he := sum_le_sum (s := univ) fun y _ => Relative.one_event hac hi (R.part y)
  rw [sum_sub_distrib,sum_add_distrib,R.norm,R.norm,add_sub_cancel_right,
    ← integral_biUnion_finset (s := R.part) univ (fun y _ => R.measurable y) (R.disjoint _)
      (fun _ _ => hi.integrableOn),R.preimage] at he
  rw [toReal_klDiv_eq_integral_klFun hac]
  simpa only [divergence,mem_univ,Set.setOf_true,setIntegral_univ] using he

end Reading

end Reading

section Channel

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

/-- Only the weights of the stated finite support are used. -/
structure Channel (X Ω : Type*) [MeasurableSpace Ω] where
  weight : X → ℝ≥0
  pos : ∀ x, 0 < weight x
  row : X → Measure Ω
  prob : ∀ x, IsProbabilityMeasure (row x)

attribute [instance] Channel.prob

namespace Channel

variable {X Ω : Type*} [MeasurableSpace Ω] (A : Channel X Ω) {P : Finset X}

def mix (P : Finset X) : Measure Ω := ∑ x ∈ P, A.weight x • A.row x

def normalized (P : Finset X) : Prop := ∑ x ∈ P, (A.weight x:ℝ) = 1

theorem support (h : A.normalized P) : P.Nonempty := by
  by_contra hn
  have ep := not_nonempty_iff_eq_empty.mp hn
  simp [normalized,ep] at h

instance (P : Finset X) : IsFiniteMeasure (A.mix P) := by
  unfold mix
  infer_instance

theorem dominates {x : X} (hx : x ∈ P) : A.weight x • A.row x ≤ A.mix P := by
  unfold mix
  exact single_le_sum (f := fun y => A.weight y • A.row y) (fun _ _ => bot_le) hx

theorem finite_kl {x : X} (hx : x ∈ P) : klDiv (A.row x) (A.mix P) ≠ ∞ :=
  Relative.finite (A.pos x) (A.dominates hx)

theorem mixture (P : Finset X) (s : Set Ω) :
    (A.mix P).real s = ∑ x ∈ P, (A.weight x:ℝ) * (A.row x).real s := by
  rw [measureReal_def,mix,Measure.finset_sum_apply, ENNReal.toReal_sum
    (fun _ _ => measure_ne_top _ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [Measure.smul_apply, ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.coe_toReal,measureReal_def]

theorem probability (h : A.normalized P) : IsProbabilityMeasure (A.mix P) := by
  have he : (A.mix P).real Set.univ = 1 := by
    rw [A.mixture]
    simpa only [probReal_univ,mul_one] using h
  constructor
  rw [measureReal_def] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    (he.trans ENNReal.toReal_one.symm)

end Channel

end Channel

section Processing

open MeasureTheory InformationTheory
open scoped ENNReal NNReal
namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)


theorem information_rows (P : Finset X) :
    T.I P = ∑ x ∈ P, T.w x * divergence (T.read x) (T.law P) := by
  have he : ∑ x ∈ P, T.cross P {x} = T.cross P P := by
    simp only [cross,col,sum_singleton,sum_mul]
    rw [sum_comm]
  rw [I, ← he, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hx : T.law {x} = T.read x := by
    ext y
    simp only [law,col,mass,sum_singleton]
    exact mul_div_cancel_left₀ _ (T.pos x).ne'
  change T.gain P {x} = _
  rw [T.gain_eq P (singleton_nonempty x),hx,mass,sum_singleton]

end Table

namespace Channel

variable {X Ω : Type*} [MeasurableSpace Ω] (A : Channel X Ω) {P : Finset X}
    {Y : Type*} [Fintype Y] (R : Reading Ω Y)

def readout : Table X Y where
  w x := A.weight x
  pos x := by exact_mod_cast A.pos x
  read x y := (A.row x).real (R.part y)
  nonneg _ _ := measureReal_nonneg
  norm _ := R.norm

def information (P : Finset X) :=
  (∑ x ∈ P, (A.weight x:ℝ) * (klDiv (A.row x) (A.mix P)).toReal) / log 2

def entropy (P : Finset X) :=
  (∑ x ∈ P, (A.weight x:ℝ) * (-log (A.weight x))) / log 2

def shells (M : Frame X) :=
  ∑ x ∈ M.base, (A.weight x:ℝ) * (M.indices x).card

theorem read_mass (h : A.normalized P) : (A.readout R).mass P = 1 := h

theorem read_law (h : A.normalized P) :
    (A.readout R).law P = fun y => (A.mix P).real (R.part y) := by
  ext y
  rw [Table.law,A.read_mass R h,div_one,A.mixture]
  rfl

theorem entropy_eq {M : Frame X} (h : A.normalized M.base) :
    (A.readout R).entropyBits M = A.entropy M.base := by
  rw [Table.entropyBits,Table.H,A.read_mass R h, log_one]
  simp only [zero_sub]
  rfl

theorem processing {M : Frame X} (h : A.normalized M.base) :
    (A.readout R).informationBits M ≤ A.information M.base := by
  letI := A.probability h
  unfold Table.informationBits information
  rw [Table.information_rows, A.read_law R h]
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (R.divergence_le (A.pos x) (A.dominates hx)) (NNReal.coe_nonneg _)

end Channel

end Processing

end LocalTest
end
