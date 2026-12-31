import ProductRates
import OneStepDecoding
import PosteriorUpdates

/-! ### TailPredict -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y}
    {g : (ℕ → A) → Z}

/-- The family need not have a countable list of generators.
One predictor is required to work for all its members. -/
def uniform (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (C : Set ((ℕ → A) → Z)) (f : (ℕ → A) → ℝ≥0∞) : Prop :=
  ∃ k : Y → ℝ≥0∞, Measurable k ∧ ∀ g ∈ C, ∀ H : Y × Z → ℝ≥0∞, Measurable H →
    (∫⁻ x, H (v x, g x) * f x ∂iid p) =
      ∫⁻ x, H (v x, g x) * k (v x) ∂iid p

def leftSections (p : Measure A) (C : Set ((ℕ → A) → Z)) : Prop :=
  ∀ g ∈ C, ∀ᵐ a ∂p, (fun x ↦ g (prepend a x)) ∈ C

lemma split_head (p : Measure A) [IsProbabilityMeasure p]
    {f : (ℕ → A) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f w ∂iid p) = ∫⁻ a, ∫⁻ x, f (prepend a x) ∂iid p ∂p := by
  conv_lhs => rw [← iid_prepend p]
  rw [lintegral_map hf measurable_prepend]
  exact lintegral_prod _ (hf.comp measurable_prepend).aemeasurable

variable {C : Set ((ℕ → A) → Z)} {f : (ℕ → A) → ℝ≥0∞}

/-- Slice first, then predict the remaining cylinder. The predictor
does not depend on the slice. There is no measurable selection in a. -/
lemma slice_integral (hv : Measurable v) (hg : Measurable g) (hf : Measurable f)
    (hs : ∀ᵐ a ∂p, (fun x ↦ g (prepend a x)) ∈ C)
    {k : Y → ℝ≥0∞} (hk : Measurable k)
    (h : ∀ g ∈ C, ∀ H : Y × Z → ℝ≥0∞, Measurable H →
      (∫⁻ x, H (v x, g x) * f x ∂iid p) =
        ∫⁻ x, H (v x, g x) * k (v x) ∂iid p)
    {F : (Y × Z) × A → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, F ((v (tailSeq 1 w),g w),w 0) * f (tailSeq 1 w) ∂iid p) =
      ∫⁻ w, F ((v (tailSeq 1 w),g w),w 0) * k (v (tailSeq 1 w)) ∂iid p := by
  rw [split_head _ (by fun_prop),split_head _ (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [hs] with a ha
  exact h _ ha (fun u ↦ F (u,a)) (hF.comp measurable_prodMk_right)

end FlagRecovery.PositionTail
end

/-! ### TailGrowth -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y}
    {g : (ℕ → A) → Z}

variable {C : Set ((ℕ → A) → Z)} [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Z] [Nonempty Z]

structure ClosedTests (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (C : Set ((ℕ → A) → Z)) where
  record : Record (iid p) v (tailSeq 1) (fun w ↦ w 0)
  observable : ∀ g ∈ C, Measurable g
  sections : leftSections p C
  sufficient : ∀ g ∈ C, Sufficient (iid p) v g (fun w ↦ w 0)

lemma grow (D : ClosedTests p v C) {f : (ℕ → A) → ℝ≥0∞}
    (hf : Measurable f) (h : uniform p v C f)
    {b : A → ℝ≥0∞} (hb : Measurable b) :
    uniform p v C (fun w ↦ b (w 0) * f (tailSeq 1 w)) := by
  obtain ⟨k,hk,hp⟩ := h
  let R := D.record
  let L := fun p : Y × A ↦ b p.2 * k (R.pull p)
  have hL : Measurable L := (hb.comp measurable_snd).mul (hk.comp R.map_pull)
  refine ⟨_,measurable_average (κ := posterior (iid p) v (fun w ↦ w 0)) hL,?_⟩
  intro g hg H hH
  let F := fun u : (Y × Z) × A ↦ H (R.push (u.1.1,u.2),u.1.2) * b u.2
  have hF : Measurable F := by have := R.map_push; unfold F; fun_prop
  have hm := D.observable _ hg
  rw [← predict_letter R.observable hm R.letter (D.sufficient g hg) hH hL]
  refine Eq.trans ?_ ((slice_integral R.observable hm hf (D.sections _ hg) hk hp hF).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [R.forward] with w hw
    simp only [F,← hw,mul_assoc]
  apply lintegral_congr_ae
  filter_upwards [R.forward,R.backward] with w hw hw'
  simp only [F,L,← hw, ← hw',mul_assoc]

end FlagRecovery.PositionTail
end

/-! ### TailBoxes -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y}
    {g : (ℕ → A) → Z}

variable {C : Set ((ℕ → A) → Z)} [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Z] [Nonempty Z]


lemma word_box (D : ClosedTests p v C) (n : ℕ) {t : ℕ → Set A}
    (ht : ∀ j, MeasurableSet (t j)) :
    uniform p v C (((Iio n).pi t).indicator 1) := by
  classical
  induction n generalizing t with
  | zero =>
    refine ⟨fun _ ↦ 1, measurable_const, fun g _ H _ ↦ ?_⟩
    apply lintegral_congr
    intro x
    simp only [Pi.one_apply, indicator_of_mem (show x ∈ (Iio 0).pi t from
      fun j hj ↦ (Nat.not_lt_zero j hj).elim)]
  | succ n ih =>
    let B := (Iio n).pi (fun i ↦ t (i+1))
    have hB : MeasurableSet B :=
      (measurableSet_pi (Set.to_countable _)).mpr (.inl fun i _ ↦ ht _)
    have hm : Measurable (B.indicator (1 : (ℕ → A) → ℝ≥0∞)) := measurable_one.indicator hB
    have e := grow D hm (ih (t := fun i ↦ t (i+1)) fun i ↦ ht _)
      ((measurable_one : Measurable (1 : A → ℝ≥0∞)).indicator (ht 0))
    convert e using 1
    ext x
    have hh : x ∈ (Iio (n+1)).pi t ↔ x 0 ∈ t 0 ∧ tailSeq 1 x ∈ B := by
      constructor
      · intro h
        exact ⟨h 0 (Nat.succ_pos _),fun j hj ↦ h (j+1) (Nat.succ_lt_succ hj)⟩
      rintro ⟨h0,hr⟩ (_ | j) hj
      · exact h0
      exact hr j (Nat.lt_of_succ_lt_succ hj)
    by_cases h : x 0 ∈ t 0 <;> simp [Set.indicator,hh,h]

lemma test_cylinder (D : ClosedTests p v C)
    {E : Set (ℕ → A)}
    (hE : E ∈ squareCylinders (fun _ : ℕ ↦ {s : Set A | MeasurableSet s})) :
    uniform p v C (E.indicator 1) := by
  obtain ⟨I, t, ht, rfl⟩ := hE
  obtain ⟨b, hb⟩ := I.finite_toSet.bddAbove
  let t' := fun i ↦ if i ∈ I then t i else Set.univ
  have ht' : ∀ i, MeasurableSet (t' i) := by
    intro i
    dsimp [t']
    split
    · exact ht i (Set.mem_univ i)
    · exact MeasurableSet.univ
  have eq : (I : Set ℕ).pi t = (Iio (b+1)).pi t' := by
    ext w
    constructor
    · intro hw i _
      by_cases hi : i ∈ I
      · simpa [t', hi] using hw i hi
      · simp [t', hi]
    · intro hw i hi
      have hi' : i ∈ I := hi
      simpa [t', hi'] using hw i (Nat.lt_succ_of_le (hb hi))
  rw [eq]
  exact word_box D _ ht'

end FlagRecovery.PositionTail
end

/-! ### TailRead -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y}
    {g : (ℕ → A) → Z}

variable {C : Set ((ℕ → A) → Z)} [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Z] [Nonempty Z]


theorem joint (D : ClosedTests p v C) (hg : g ∈ C) :
    Sufficient (iid p) v g id := by
  let ρ := (iid p).map fun x ↦ ((v x,x),g x)
  let ν := ((iid p).map fun x ↦ (v x,x)) ⊗ₘ
    (posterior (iid p) v g).comap Prod.fst measurable_fst
  have hr : ρ.map flipLast = ν.map flipLast := by
    apply ext_cylinders
    intro R hR E hE
    have hm : MeasurableSet E := by
      rw [← generateFrom_squareCylinders (α := fun _ : ℕ ↦ A)]
      exact MeasurableSpace.measurableSet_generateFrom hE
    obtain ⟨k,hk,h⟩ := test_cylinder D hE
    have hu : Predicted (iid p) v g (E.indicator 1) := ⟨k,hk,h g hg⟩
    exact hu.rectangle D.record.observable (D.observable g hg) measurable_id hR hm
  have h := congrArg (Measure.map
    (flipLast : (Y × Z) × (ℕ → A) → (Y × (ℕ → A)) × Z)) hr
  rw [Measure.map_map measurable_flipLast measurable_flipLast,
    Measure.map_map measurable_flipLast measurable_flipLast] at h
  change ρ.map id = ν.map id at h
  rw [Measure.map_id,Measure.map_id] at h
  exact h

/-- On the one-sided independent source, one-step sufficiency for
all the tests in a class closed under almost every left section
already determines every test in the class. -/
theorem read_tests (D : ClosedTests p v C) (hg : g ∈ C) :
    ∃ d : Y → Z, Measurable d ∧ ∀ᵐ w ∂iid p, d (v w) = g w := by
  exact decode_prediction D.record.observable measurable_id _
    (joint D hg) ⟨g ∘ Prod.snd, (D.observable g hg).comp measurable_snd, ae_of_all _ fun _ ↦ rfl⟩

end FlagRecovery.PositionTail
end
