import Threshold
import Mathlib.Probability.ProductMeasure

/-! Countable conditional alphabets, including zero weights. The prefix
identity here is exact for the product of the letter laws of a fixed
environment; these need not be identical. -/
noncomputable section
open MeasureTheory Measure Filter Topology Set
open scoped ENNReal
namespace Critical.Selected

variable {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]

def letters (n : ℕ) (x : ℕ → A) (i : Fin n) := x i

omit [MeasurableSingletonClass A] in
theorem letters_meas (n : ℕ) : Measurable (letters (A := A) n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i:ℕ)

def information (n : ℕ) (x : ℕ → A) := ∑ i ∈ Finset.range n, -Real.log ((p i).real {x i})

def feasible (p : ℕ → Measure A) := {x : ℕ → A | ∀ i, p i {x i} ≠ 0}

theorem word_mass {x : ℕ → A} (hx : x ∈ feasible p) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-information p n x)) =
      infinitePi p (letters n ⁻¹' {letters n x}) := by
  have eq : letters n ⁻¹' {letters n x} = Set.pi (Finset.range n) (fun i => {x i}) := by
    ext y
    constructor
    · intro h i hi
      exact congrFun (show letters n y = letters n x from h) ⟨i,Finset.mem_range.mp hi⟩
    · intro h
      exact funext fun i => h i.val (Finset.mem_range.mpr i.isLt)
  rw [eq,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    information,Finset.sum_neg_distrib,neg_neg,Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  apply Finset.prod_congr rfl
  intro i _
  have pos := ENNReal.toReal_pos (hx i) (measure_ne_top _ _)
  rw [measureReal_def,Real.exp_log pos,ENNReal.ofReal_toReal (measure_ne_top _ _)]

variable [Countable A]

theorem positive_letters : ∀ᵐ x ∂infinitePi p, x ∈ feasible p := by
  apply ae_all_iff.mpr
  intro i
  let D := {a | p i {a} = 0}
  have zero : p i D = 0 := by
    have sub : D ⊆ ⋃ a : D, {a.val} := fun a ha => mem_iUnion.mpr ⟨⟨a,ha⟩,rfl⟩
    exact measure_mono_null sub (measure_iUnion_null fun a => a.property)
  have mD : MeasurableSet D := D.to_countable.measurableSet
  have map : (infinitePi p).map (fun x => x i) = p i := Measure.infinitePi_map_eval p i
  rw [← map,Measure.map_apply (measurable_pi_apply i) mD] at zero
  simpa only [ae_iff,ne_eq,not_not] using zero

variable {E P : Type*} [MetricSpace E] {I : Type}

/-- At fixed marks the finite prefix is a countable partition, even for
uncountable original marks. No ambient-alphabet entropy enters. -/
theorem cylinder_windows {n : ℕ} {past : (ℕ → A) → P}
    (adapt : ∀ x y, letters n x = letters n y → past x = past y)
    {B : Set (ℕ → A)} (valid : B ⊆ feasible p)
    {f : (ℕ → A) → E} {K L : ℝ} {v : (ℕ → A) → I → ℝ}
    (chart : ∀ y ∈ B, scaledChart (f '' ((letters n ⁻¹' {letters n y}) ∩ B)) K L (v y)) :
    Windows (infinitePi p) past B f K L v (information p n) := by
  refine ⟨Fin n → A,inferInstance,letters n,
    fun a => (measurableSet_singleton a).preimage (letters_meas n),adapt,?_⟩
  intro a y hy
  have eq : letters n y = a := hy.1
  subst a
  exact ⟨(word_mass p (valid hy.2) n).le,chart y hy.2⟩

end Critical.Selected
