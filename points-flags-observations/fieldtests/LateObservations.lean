import ProductRates
import ReadableTests

/-! ### TailPositions -/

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

variable {G M : Type*} [MeasurableSpace G] [MeasurableSpace M]
    [Monoid G] {L : A → G} {m : A → M}

/-- The observation contains the entire mark tape, even before n,
but only exact products with length at least n. -/
def view (L : A → G) (m : A → M) (n : ℕ) (w : ℕ → A) :=
  (m ∘ w, fun k : ℕ ↦ position L (takeWord (k+n) w))

lemma measurable_view [MeasurableMul₂ G] (hL : Measurable L) (hm : Measurable m) (n : ℕ) :
    Measurable (view L m n) :=
  (measurable_pi_lambda _ fun i ↦ hm.comp (measurable_pi_apply i)).prodMk
    (measurable_pi_lambda _ fun k ↦
      (measurable_position hL (k+n)).comp (measurable_takeWord (k+n)))

def advance (L : A → G) (m : A → M) (a : A) (v : (ℕ → M) × (ℕ → G)) :=
  (prepend (m a) v.1,fun k ↦ L a * v.2 k)

omit [MeasurableSpace A] in
lemma measurable_advance [MeasurableMul₂ G] (L : A → G) (m : A → M) (a : A) :
    Measurable (advance L m a) := by
  have hf : Measurable (fun v : (ℕ → M) × (ℕ → G) ↦ prepend (m a) v.1) :=
    measurable_prepend.comp (measurable_const.prodMk measurable_fst)
  exact hf.prodMk (measurable_pi_lambda _ fun i ↦
    measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))

omit [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A] in
lemma append_head (L : A → G) (m : A → M) (a : A) (w : ℕ → A) (n : ℕ) :
    view L m (n+1) (prepend a w) = advance L m a (view L m n w) := by
  apply Prod.ext
  · funext i
    cases i <;> rfl
  funext k
  exact position_step L (takeWord (k+n+1) (prepend a w))

/-- A measurable version for every time, with arbitrary null
modifications permitted separately at each time. -/
def Late (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (g : (ℕ → A) → Z) : Prop :=
  Measurable g ∧ ∀ n : ℕ, ∃ f : (ℕ → M) × (ℕ → G) → Z, Measurable f ∧
    ∀ᵐ w ∂iid p, f (view L m n w) = g w

lemma Late.pair (hv : Late p L m v) (hg : Late p L m g) :
    Late p L m (fun w ↦ (v w,g w)) := by
  refine ⟨hv.1.prodMk hg.1,fun n ↦ ?_⟩
  obtain ⟨F,hF,h⟩ := hv.2 n
  obtain ⟨J,hJ,e⟩ := hg.2 n
  exact ⟨_,hF.prodMk hJ,(h.and e).mono fun _ h' ↦ Prod.ext h'.1 h'.2⟩

lemma Late.post (hg : Late p L m g) {f : Z → Y} (hf : Measurable f) :
    Late p L m (f ∘ g) := by
  refine ⟨hf.comp hg.1,fun n ↦ ?_⟩
  obtain ⟨F,hF,h⟩ := hg.2 n
  exact ⟨_,hf.comp hF,h.mono fun _ e ↦ congrArg f e⟩

end FlagRecovery.PositionTail
end

/-! ### TailSections -/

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

variable {G M : Type*} [MeasurableSpace G] [MeasurableSpace M]
    [Monoid G] {L : A → G} {m : A → M}

lemma Late.section_ae [MeasurableMul₂ G] (hg : Late p L m g) :
    ∀ᵐ a ∂p, Late p L m (fun w ↦ g (prepend a w)) := by
  choose f hf he using hg.2
  have hs : ∀ᵐ a ∂p, ∀ n : ℕ, ∀ᵐ w ∂iid p,
      f (n+1) (view L m (n+1) (prepend a w)) = g (prepend a w) := by
    rw [ae_all_iff]
    intro n
    have h : ∀ᵐ u ∂p.prod (iid p),
        f (n+1) (view L m (n+1) (prepend u.1 u.2)) = g (prepend u.1 u.2) := by
      refine ae_of_ae_map (μ := p.prod (iid p))
        (p := fun w ↦ f (n+1) (view L m (n+1) w) = g w)
        measurable_prepend.aemeasurable ?_
      rw [iid_prepend]
      exact he _
    exact Measure.ae_ae_of_ae_prod h
  filter_upwards [hs] with a ha
  refine ⟨hg.1.comp (measurable_prepend.comp measurable_prodMk_left),fun n ↦ ?_⟩
  refine ⟨_,(hf (n+1)).comp (measurable_advance L m a),?_⟩
  filter_upwards [ha n] with w hw
  rw [Function.comp_apply,← append_head]
  exact hw

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Z] [Nonempty Z]

theorem tail_test [MeasurableMul₂ G] (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (h : ∀ f : (ℕ → A) → Z, Late p L m f → Sufficient (iid p) v f (fun w ↦ w 0))
    (hg : Late p L m g) :
    ∃ d : Y → Z, Measurable d ∧ ∀ᵐ w ∂iid p, d (v w) = g w := by
  have hu : ClosedTests p v {f : (ℕ → A) → Z | Late p L m f} :=
    ⟨D,fun _ H ↦ H.1,fun _ H ↦ Late.section_ae H,h⟩
  exact read_tests hu hg

end FlagRecovery.PositionTail
end
