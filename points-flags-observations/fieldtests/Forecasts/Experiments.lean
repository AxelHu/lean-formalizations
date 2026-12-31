import Forecasts.Reports

/-! # An observation predicted from a candidate label -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Forecasts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular

section Menus

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    {z : Ω → Z} {Q : Ω → U}

/-- A prediction need be measurable only at each fixed report. The label
used for a window can have an arbitrary countable range. -/
structure Panel (Ω Y A Z U : Type*) [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace Z] [MeasurableSpace U] where
  start : ℕ
  span : ℕ
  label : Ω → U
  guess : U → ∀ i, History Y A i → Z
  label_m : Measurable label
  guess_m : ∀ u i, Measurable (guess u i)

variable (P : Panel Ω Y A Z U)

def Panel.stop := P.start + P.span

def Panel.readable (μ : Measure Ω) (v : Ω → Y) (z : Ω → Z) (a : Ω → A) (T : Ω → Ω) :=
  ∃ q : History (Y × Z) A P.start → U, Measurable q ∧
    ∀ᵐ x ∂μ, q (past (pair v z) a T P.start x) = P.label x

def Panel.miss [MetricSpace Z] (v : Ω → Y) (z : Ω → Z) (a : Ω → A)
    (T : Ω → Ω) (x : Ω) :=
  ∑ j ∈ Finset.range P.span, min 1 (dist (z (T^[P.start+j] x))
    (P.guess (P.label x) (P.start+j) (past v a T (P.start+j) x)))

def Panel.use (D : Record μ v T a) (g : (Y × Z) × A → ℝ) : U → Scores Y A :=
  fun u i r ↦ g ((current D i r.1,P.guess u i r.1),r.2)

lemma Panel.use_m (D : Record μ v T a) {g : (Y × Z) × A → ℝ} (hg : Measurable g)
    (u : U) (j) : Measurable (P.use D g u j) :=
  hg.comp ((((current_m D j).comp measurable_fst).prodMk
    ((P.guess_m u j).comp measurable_fst)).prodMk measurable_snd)

lemma Panel.safe [StandardBorelSpace A] [Nonempty A] [IsProbabilityMeasure μ]
    (D : Record μ v T a) {g : (Y × Z) × A → ℝ} (hg : Wagers.Fair (posterior μ v a) g)
    (u : U) (j) : Safe D j (P.use D g u j) :=
  fun r ↦ hg (current D j r) (P.guess u j r)

lemma Panel.miss_nn [MetricSpace Z] (x : Ω) : 0 ≤ P.miss v z a T x :=
  Finset.sum_nonneg fun _ _ ↦ le_min zero_le_one dist_nonneg

theorem Panel.tracking [MetricSpace Z] [IsProbabilityMeasure μ] (D : Record μ v T a)
    {g : (Y × Z) × A → ℝ} {b L : ℝ} (hg : Wagers.Regular g b L) {x : Ω}
    (hx : ∀ j, current D j (past v a T j x) = v (T^[j] x)) :
    Orbit.score T (Wagers.read g v a z) P.stop x -
    Orbit.score T (Wagers.read g v a z) P.start x -
    score v a T P.label (P.use D g) P.start P.span x ≤ (2*b+L+1) * P.miss v z a T x := by
  rw [Orbit.score,Orbit.score,Panel.stop,Finset.sum_range_add,add_sub_cancel_left,
    score,← Finset.sum_sub_distrib,Panel.miss,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simp only [Wagers.read,Panel.use,hx]
  exact Wagers.score_error hg _ _ _ _

end Menus

section Tails

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {z : Ω → Z} {s : ℝ}
variable {U : Type*} [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
    {Q : Ω → U} {q : Y × Z → U}
variable [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

def Panel.valid (P : Panel Ω Y A Z U) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → Y) (z : Ω → Z) (a : Ω → A) (T : Ω → Ω)
    (f : Ω → ℝ) (C t : ℝ) (x : Ω) :=
  (Orbit.score T f P.stop x - Orbit.score T f P.start x - C * P.miss v z a T x - t ≤
    profit μ v a T P.label P.start P.span x) ∧
  (P.readable μ v z a T → profit μ v a T P.label P.start P.span x ≤
    increment T (reading μ v z a) P.start P.stop x + t)

theorem panels (D : Record μ v T a) (E : Record μ (pair v z) T a)
    (hi : info μ v z a ≠ ∞) {c : ℝ} (hc : c < (info μ v z a).toReal) :
    ∃ (f : Ω → ℝ) (C : ℝ), Measurable f ∧ Integrable f μ ∧
      c < (∫ x, f x ∂μ) ∧ 0 ≤ C ∧ ∀ (P : Panel Ω Y A Z U) (t : ℝ),
      μ {x | ¬P.valid μ v z a T f C t x} ≤ 4 * mass (-t) := by
  obtain ⟨g,b,L,hg,hf,hh⟩ := Wagers.earn (μ := μ) (K := posterior μ v a)
    D.observable E.observable.snd D.letter (c := c) (.inr hc)
  let f := Wagers.read g v a z
  have hm : Measurable f := hg.measurable.comp (E.observable.prodMk D.letter)
  refine ⟨f,2*b+L+1,hm,Wagers.int hm (fun x ↦ hg.bound _),hh,
    by linarith only [hg.cost,hg.rate],?_⟩
  intro P t
  let A' := fun x ↦ score v a T P.label (P.use D g) P.start P.span x - t ≤
    profit μ v a T P.label P.start P.span x
  let B' := fun x ↦ P.readable μ v z a T → profit μ v a T P.label P.start P.span x ≤
    increment T (reading μ v z a) P.start P.stop x + t
  have h₁ : μ {x | ¬ A' x} ≤ mass (-t) :=
    predict D P.label_m (P.use_m D hg.measurable) (P.safe D hf) P.start P.span t
  have h₂ : μ {x | ¬ B' x} ≤ mass (-t) := by
    by_cases h : P.readable μ v z a T
    · obtain ⟨q,hq,he⟩ := h
      refine le_trans (measure_mono ?_) (upper D E hi P.label_m hq he P.span t)
      exact fun _ hnot h' ↦ hnot fun _ ↦ h'
    simp [B',h]
  refine le_trans (measure_mono_ae (t := {x | ¬A' x} ∪ {x | ¬B' x}) ?_)
    ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
  · filter_upwards [ae_all_iff.mpr (state D)] with x hx
    intro hbad
    by_contra h
    have ha : A' x := Classical.byContradiction fun hh ↦ h (.inl hh)
    have hb : B' x := Classical.byContradiction fun hh ↦ h (.inr hh)
    refine hbad ⟨?_,hb⟩
    have hh' := P.tracking D (z := z) hg hx
    unfold A' at ha
    unfold f
    linarith only [hh',ha]
  rw [← two_mul]
  exact mul_le_mul_left (by norm_num : (2:ℝ≥0∞) ≤ 4) _

end Tails

end Forecasts
end
