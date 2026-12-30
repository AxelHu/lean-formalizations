import TailInformation
import ProductContraction
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! ### TailRecord -/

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

variable {M : Type*} [MeasurableSpace M] {m : A → M}

/-- On the iid tape, a record observable in the two directions
is admissible with any attached sequence of marks. -/
def store_marks (hm : Measurable m) (hv : Measurable v) {F B : Y × A → Y}
    (hF : Measurable F) (hB : Measurable B)
    (he : ∀ᵐ w ∂iid p, v w = F (v (tailSeq 1 w),w 0))
    (hb : ∀ᵐ w ∂iid p, v (tailSeq 1 w) = B (v w,w 0)) :
    Record (iid p) (visible m v) (tailSeq 1) first where
  observable := visible_measurable hm hv
  shift := measurable_tailSeq 1
  letter := measurable_first
  fresh := by
    refine ⟨Kernel.const _ p,inferInstance,visible_measurable hm hv,?_⟩
    have h : (Kernel.const ((ℕ → M) × Y) p).comap (visible m v) (visible_measurable hm hv) =
        Kernel.const _ p := by
      ext w s
      rfl
    rw [h,Measure.compProd_const]
    exact PairCost.peel p
  push := fun u ↦ (prepend (m u.2) u.1.1,F (u.1.2,u.2))
  map_push := (measurable_prepend.comp
      ((hm.comp measurable_snd).prodMk measurable_fst.fst)).prodMk
    (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  forward := by
    filter_upwards [he] with w hw
    refine Prod.ext ?_ hw
    funext j
    cases j <;> rfl
  pull := fun u ↦ (tailSeq 1 u.1.1,B (u.1.2,u.2))
  map_pull := ((measurable_tailSeq 1).comp measurable_fst.fst).prodMk
    (hB.comp (measurable_fst.snd.prodMk measurable_snd))
  backward := hb.mono fun _ hx ↦ Prod.ext rfl hx

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}

def action_record (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) :
    Record (iid p) (visible m v) (tailSeq 1) first := by
  refine store_marks hm hv (F := fun u ↦ L u.2 • u.1)
    (B := fun u ↦ (L u.2)⁻¹ • u.1) (by fun_prop) (by fun_prop) he ?_
  filter_upwards [he] with w hw
  simp only [hw,inv_smul_smul]

end FlagRecovery.PositionTail
end

/-! ### TailLimits -/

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

variable [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] [Nonempty Y]

/-- A subsequence of exact positions suffices. Marks used by the
estimator may include the whole tape, at every depth. -/
theorem of_position_limit (hv : Measurable v)
    {n : ℕ → ℕ} (hn : ∀ i, i ≤ n i) {F : ℕ → (ℕ → M) × G → Y}
    (hF : ∀ i, Measurable (F i))
    (h : ∀ᵐ w ∂iid p, Tendsto (fun i ↦ F i (marks m w,position L (takeWord (n i) w)))
      atTop (𝓝 (v w))) : Late p L m v := by
  refine ⟨hv, fun j ↦ ?_⟩
  let f := fun i (u : (ℕ → M) × (ℕ → G)) ↦ F (i+j) (u.1,u.2 (n (i+j)-j))
  have hf (i) : Measurable (f i) :=
    (hF _).comp (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))
  refine ⟨_, (StronglyMeasurable.limUnder (l := atTop) (f := f)
    (fun i ↦ (hf i).stronglyMeasurable)).measurable, ?_⟩
  filter_upwards [h] with w hw
  apply Tendsto.limUnder_eq
  refine (hw.comp (tendsto_add_atTop_nat j)).congr ?_
  intro i
  have hle := (Nat.le_add_left j i).trans (hn (i+j))
  exact congrArg (fun l : ℕ ↦ F (i+j) (m ∘ w,position L (takeWord l w)))
    (Nat.sub_add_cancel hle).symm

theorem of_positions (hv : Measurable v) {Q : ℕ → G → Y} (hq : ∀ i, Measurable (Q i))
    (h : ∀ᵐ w ∂iid p, Tendsto (fun i ↦ Q i (position L (takeWord i w))) atTop (𝓝 (v w))) :
    Late p L m v := by
  exact of_position_limit hv (n := id) (fun _ ↦ le_rfl)
    (F := fun i u ↦ Q i u.2) (fun i ↦ (hq i).comp measurable_snd) h

end FlagRecovery.PositionTail
end

/-! ### TailEvents -/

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

open PairCost
variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M]
    [StandardBorelSpace Y] [Nonempty Y]

/-- Membership in the completed factor sigma field modulo the ambient
null sets. E need not itself be Borel. -/
def seen {X : Type*} [MeasurableSpace X]
    (p : Measure A) [IsProbabilityMeasure p] (q : (ℕ → A) → X)
    (E : Set (ℕ → A)) : Prop :=
  ∃ S : Set X, MeasurableSet S ∧ ∀ᵐ w ∂iid p, w ∈ E ↔ q w ∈ S

def tail_event (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (E : Set (ℕ → A)) : Prop :=
  ∀ n : ℕ, seen p (view L m n) E

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M]
  [StandardBorelSpace Y] [Nonempty Y] in
lemma late_event (hv : Late p L m v) {E : Set (ℕ → A)} (h : seen p (visible m v) E) :
    tail_event p L m E := by
  obtain ⟨S,hS,hs⟩ := h
  intro n
  obtain ⟨f,hf,he⟩ := hv.2 n
  refine ⟨_, (measurable_fst.prodMk hf) hS, ?_⟩
  filter_upwards [he,hs] with w hw hx
  change w ∈ E ↔ (marks m w,f (view L m n w)) ∈ S
  rw [hw]
  exact hx

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M] in
lemma event_code [MeasurableMul₂ G] (hL : Measurable L) (hm : Measurable m)
    {E : Set (ℕ → A)} (ht : tail_event p L m E) :
    ∃ g : (ℕ → A) → ℝ, Late p L m g ∧ ∀ᵐ w ∂iid p, w ∈ E ↔ g w = 1 := by
  classical
  choose S hS hs using ht
  let f := fun n ↦ (S n).indicator (1 : (ℕ → M) × (ℕ → G) → ℝ)
  have hf (n) : Measurable (f n) := measurable_one.indicator (hS n)
  refine ⟨f 0 ∘ view L m 0,⟨(hf 0).comp (measurable_view hL hm _),fun n ↦ ?_⟩,?_⟩
  · refine ⟨f n,hf n,?_⟩
    filter_upwards [hs 0,hs n] with w hw hn
    by_cases h : w ∈ E <;> simp [f,Set.indicator, ← hw,← hn,h]
  filter_upwards [hs 0] with w hw
  by_cases h : w ∈ E <;> simp [f,Set.indicator,← hw,h]

variable [MeasurableMul₂ G]

theorem all_events (hL : Measurable L) (hm : Measurable m) (hv : Late p L m v)
    (D : Record (iid p) (visible m v) (tailSeq 1) first) (h : residual p L m v = 0)
    (E : Set (ℕ → A)) : tail_event p L m E ↔ seen p (visible m v) E := by
  refine ⟨fun ht ↦ ?_, late_event hv⟩
  obtain ⟨g,hg,he⟩ := event_code hL hm ht
  obtain ⟨d,hd,hu⟩ := read_late hm hv.1 D h hg
  refine ⟨_,hd (measurableSet_singleton (1:ℝ)),?_⟩
  filter_upwards [he,hu] with w hw hx
  change w ∈ E ↔ d (visible m v w) = 1
  rwa [hx]

end FlagRecovery.PositionTail
end

/-! ### TailAction -/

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

open PairCost

variable {G M : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] [TopologicalSpace Y] [PolishSpace Y]
    [BorelSpace Y] [Nonempty Y] [MeasurableSpace M]
    [StandardBorelSpace M] [Nonempty M] [StandardBorelSpace A] [Nonempty A]
    {L : A → G} {m : A → M}

/-- A group boundary obtained as an almost sure limit of readouts
of exact positions, together with the marks. The residual formulation
does not require finite information. -/
theorem limit_boundary (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    {Q : ℕ → G → Y} (hq : ∀ i, Measurable (Q i))
    (h : ∀ᵐ w ∂iid p, Tendsto (fun i ↦ Q i (position L (takeWord i w))) atTop (𝓝 (v w)))
    (hz : residual p L m v = 0)
    (E : Set (ℕ → A)) : tail_event p L m E ↔ seen p (visible m v) E :=
  all_events hL hm (of_positions hv hq h) (action_record hL hm hv he) hz E

theorem finite_boundary (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    {Q : ℕ → G → Y} (hq : ∀ i, Measurable (Q i))
    (h : ∀ᵐ w ∂iid p, Tendsto (fun i ↦ Q i (position L (takeWord i w))) atTop (𝓝 (v w)))
    (hi : excess (iid p) (marks m) first v ≠ ∞)
    (hr : rate p L m ≤ excess (iid p) (marks m) first v)
    (E : Set (ℕ → A)) : tail_event p L m E ↔ seen p (visible m v) E :=
  limit_boundary hL hm hv he hq h (no_deficit hm (of_positions hv hq h) hi hr) E

end FlagRecovery.PositionTail
end
