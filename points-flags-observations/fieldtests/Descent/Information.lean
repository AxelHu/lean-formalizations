import Typical.Cases

/-! # Information about an observable factoring through the steps -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Descent
open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical

section Map

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
def steps (L : A → G) (w : ℕ → A) : ℕ → G := L ∘ w

omit [IsProbabilityMeasure q] in
theorem steps_law (hL : MeasurePreserving L p q) :
    MeasurePreserving (steps L) (iid p) (iid q) := by
  refine ⟨measurable_pi_lambda _ (fun i => hL.measurable.comp (measurable_pi_apply i)),?_⟩
  have he := Measure.infinitePi_map_pi (ι := ℕ) (X := fun _ => A) (Y := fun _ => G)
    (fun _ => p) (f := fun _ => L) (fun _ => hL.measurable)
  dsimp only at he
  rw [hL.map_eq] at he
  exact he

omit [MeasurableSpace A] [MeasurableSpace G] in
theorem steps_prepend (L : A → G) (a : A) (w : ℕ → A) :
    steps L (prepend a w) = prepend (L a) (steps L w) := by
  funext i
  cases i <;> rfl

omit [MeasurableSpace A] [MeasurableSpace G] in
theorem steps_tail (L : A → G) (n : ℕ) (w : ℕ → A) :
    steps L (tailSeq n w) = tailSeq n (steps L w) := rfl

theorem port {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν)
    {P : Y → Prop} (hm : MeasurableSet {y | P y}) (h : ∀ᵐ w ∂μ, P (f w)) : ∀ᵐ y ∂ν, P y := by
  rwa [← hf.map_eq,ae_map_iff hf.measurable.aemeasurable hm]

theorem port_eq {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableEq Z] {μ : Measure X} {ν : Measure Y} {f : X → Y}
    {a b : Y → Z} (hf : MeasurePreserving f μ ν) (ha : Measurable a) (hb : Measurable b)
    (h : ∀ᵐ w ∂μ, a (f w) = b (f w)) : ∀ᵐ y ∂ν, a y = b y :=
  port hf (measurableSet_eq_fun ha hb) h

end Map

section Joint

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable {Y : Type*} [MeasurableSpace Y] {y : (ℕ → G) → Y}
def branch (q : Measure G) [IsProbabilityMeasure q] (hy : Measurable y) : Kernel G Y :=
  law (iid q) (hy.comp measurable_prepend)

instance (hy : Measurable y) : IsMarkovKernel (branch q hy) := by
  unfold branch
  infer_instance

theorem branch_pull (hL : MeasurePreserving L p q)
    (hy : Measurable y) :
    (branch q hy).comap L hL.measurable =
      law (iid p) ((hy.comp (steps_law hL).measurable).comp measurable_prepend) := by
  ext1 a
  rw [Kernel.comap_apply,branch,law_apply,law_apply]
  have hm : Measurable fun w => y (prepend (L a) w) :=
    hy.comp (measurable_prepend.comp (measurable_const.prodMk measurable_id))
  change (iid q).map (fun w => y (prepend (L a) w)) =
    (iid p).map (fun w => y (steps L (prepend a w)))
  rw [← (steps_law hL).map_eq,Measure.map_map hm (steps_law hL).measurable]
  exact congrArg (Measure.map · (iid p)) (funext fun w => congrArg y (steps_prepend L a w).symm)

/-- The prediction kernel only sees the first step, even for an
arbitrary measurable test on the whole sequence of steps. -/
theorem joint (hL : MeasurePreserving L p q) (hy : Measurable y) :
    (iid p).map (fun w => (first w,y (steps L w))) =
      p ⊗ₘ (branch q hy).comap L hL.measurable := by
  have hm : Measurable (fun w => (first w,y (steps L w))) :=
    measurable_first.prodMk (hy.comp (steps_law hL).measurable)
  rw [branch_pull hL hy,law_joint]
  conv_lhs => rw [← iid_prepend p,Measure.map_map hm measurable_prepend]
  rfl

theorem joint_id (q : Measure G) [IsProbabilityMeasure q] (hy : Measurable y) :
    (iid q).map (fun w => (first w,y w)) = q ⊗ₘ branch q hy := by
  rw [branch,law_joint]
  conv_lhs => rw [← iid_prepend q,Measure.map_map (measurable_first.prodMk hy) measurable_prepend]
  rfl

end Joint

section Information

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable {Y : Type*} [MeasurableSpace Y] {y : (ℕ → G) → Y}
variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace G] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y}
/-- First-letter information is preserved under passage to the actual
step process. Equality holds in the extended nonnegative reals. -/
theorem info_eq (hL : MeasurePreserving L p q) (hy : Measurable y)
    (h : ∀ᵐ w ∂iid p, v w = y (steps L w)) :
    Probe.info (iid p) first v = Probe.info (iid q) first y := by
  have he : (iid p).map (fun w => (first w,v w)) =
      (iid p).map (fun w => (first w,y (steps L w))) :=
    Measure.map_congr (h.mono fun _ hw => Prod.ext rfl hw)
  have hν : (iid p).map v = (iid q).map y := by
    rw [← (steps_law hL).map_eq,Measure.map_map hy (steps_law hL).measurable]
    exact Measure.map_congr h
  let ν := (iid q).map y
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hy.aemeasurable
  have hconst : (Kernel.const G ν).comap L hL.measurable = Kernel.const A ν := by
    ext1 a
    rw [Kernel.comap_apply,Kernel.const_apply,Kernel.const_apply]
  have hk := pull_cost p hL.measurable (branch q hy) (Kernel.const G ν)
  rw [hconst,hL.map_eq,Measure.compProd_const,Measure.compProd_const] at hk
  rw [Probe.info,Probe.info,he,joint hL hy,joint_id q hy,first_law,first_law,hν]
  exact hk

variable {M N : Type*} [MeasurableSpace M] [MeasurableSpace N] [MeasurableSingletonClass M]
    [MeasurableSingletonClass N] [Subsingleton M] [Subsingleton N] [Nonempty Y]
    {m : A → M} {r : G → N}

theorem excess_eq (hL : MeasurePreserving L p q) (hm : Measurable m) (hr : Measurable r)
    (hv : Measurable v) (hy : Measurable y) (h : ∀ᵐ w ∂iid p, v w = y (steps L w)) :
    excess (iid p) (marks m) first v = excess (iid q) (marks r) first y := by
  rw [Probe.trivial_base (measurable_marks hm) measurable_first hv,
    Probe.trivial_base (measurable_marks hr) measurable_first hy]
  exact info_eq hL hy h

end Information

end LocalTest.Masked.Descent
end
