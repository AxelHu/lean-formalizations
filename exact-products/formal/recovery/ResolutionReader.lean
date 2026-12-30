import ResolutionWords
import StoppedPredictions
import DiameterMoments

/-! ### ObserverScan -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address FlagRecovery.Stopped

variable {A : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]

def scanner (S : Set (List A)) : Plan A (List A) where
  live := S
  go q := q.1 ++ [q.2]
  test := trivial
  step := measurable_of_countable _

/-- Up to truncation, the scanner sees precisely the obstructions
along the path until it first exits S. -/
lemma scan (S : Set (List A)) (n : ℕ) (s : List A) (x : ℕ → A) :
    let k := (scanner S).steps (tailSeq 1) (fun w ↦ w 0) n s x
    (scanner S).state (tailSeq 1) (fun w ↦ w 0) n s x = s ++ start k x ∧
      ∀ m < k, s ++ start m x ∈ S := by
  induction n generalizing s x with
  | zero => simp [Plan.steps,Plan.state]
  | succ n ih =>
    dsimp only
    rw [Plan.steps,Plan.state]
    split
    · rename_i h
      have ht := ih (s ++ [x 0]) (tailSeq 1 x)
      refine ⟨ht.1.trans (extend _ _ _),?_⟩
      intro m hm
      cases m with
      | zero => simpa using (show s ∈ S from h)
      | succ m =>
        rw [← extend]
        exact ht.2 m (Nat.lt_of_succ_lt_succ hm)
    simp

variable {ι : Type*} [Fintype ι] {n : ι → ℕ} {u : ι → ℕ → A} {S : Set (List A)}

lemma count_reads (h : ∀ s ∈ S, ∃ i, start (n i) (u i) = s)
    (l : ℕ) (x : ℕ → A) :
    ((scanner S).steps (tailSeq 1) (fun w ↦ w 0) l [] x : ℝ≥0∞) ≤
      ∑ i, (begins (n i) (u i)).indicator (fun _ ↦ (1:ℝ≥0∞)) x := by
  classical
  let k := (scanner S).steps (tailSeq 1) (fun w ↦ w 0) l [] x
  have hf (j : Fin k) : ∃ i, start (n i) (u i) = start j x :=
    h _ ((scan S l [] x).2 j j.isLt)
  choose f he using hf
  let T := Finset.univ.filter (fun i ↦ x ∈ begins (n i) (u i))
  have hi : Function.Injective f := by
    intro j z hj
    apply Fin.ext
    exact cast_length <| (he j).symm.trans (by rw [hj,he])
  have hm (j : Fin k) : f j ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,same_start.mp ?_⟩
    exact (congrArg (fun t ↦ start t x) (cast_length (he j))).trans (he j).symm
  have hb : k ≤ T.card := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card_of_injOn f (s := Finset.univ) (t := T) (fun j _ ↦ hm j) hi.injOn
  have ht : (T.card : ℝ≥0∞) = ∑ i, (begins (n i) (u i)).indicator
      (fun _ ↦ (1:ℝ≥0∞)) x := by
    simp [T,Finset.sum_boole,indicator]
  rw [← ht]
  exact Nat.cast_le.mpr hb

end FlagRecovery.Erasure
end

/-! ### ObserverCost -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address FlagRecovery.Stopped

variable {A : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]


variable {ι : Type*} [Fintype ι] {n : ι → ℕ} {u : ι → ℕ → A} {S : Set (List A)}

lemma scan_price (p : Measure A) [IsProbabilityMeasure p]
    (h : ∀ s ∈ S, ∃ i, start (n i) (u i) = s) (l : ℕ) :
    (scanner S).work (iid p) (tailSeq 1) (fun w ↦ w 0) l [] ≤
      ∑ i, iid p (begins (n i) (u i)) := by
  unfold Plan.work
  refine (lintegral_mono (count_reads h l)).trans ?_
  have hm (i) := (begins_reads (n i) (u i)).measurable
  rw [lintegral_finset_sum _ (fun i _ ↦ measurable_const.indicator (hm i))]
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by rw [lintegral_indicator_const (hm i),one_mul])

lemma scan_record (S : Set (List A)) (n : ℕ) (x : ℕ → A) :
    x ∈ cylinder ((scanner S).state (tailSeq 1) (fun w ↦ w 0) n [] x) := by
  rw [(scan S n [] x).1,List.nil_append]
  exact contains _ _

omit [Finite A] [MeasurableSingletonClass A] in
lemma first_independent (p : Measure A) [IsProbabilityMeasure p] :
    (iid p).map (fun w ↦ (w 0,tailSeq 1 w)) = p.prod (iid p) := by
  conv_lhs =>
    rw [← iid_prepend p,Measure.map_map
      ((measurable_pi_apply 0).prodMk (measurable_tailSeq 1)) measurable_prepend]
  exact Measure.map_id

end FlagRecovery.Erasure
end

/-! ### ObserverTerminal -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address FlagRecovery.Stopped
open PairCost FlagRecovery.Polygon

variable {A Z Y : Type*} [Finite A] [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {g : (ℕ → A) → Z} {v : (ℕ → A) → Y} {r : ℝ}
    {p : Measure A} [IsProbabilityMeasure p]

def confirms (Y : Type*) (g : (ℕ → A) → Z) (r : ℝ) :=
  {q : (Y × List A) × Z | q.1.2 ∉ wide g r ∧ q.2 ∈ g '' cylinder q.1.2}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] in
lemma confirms_event (hg : Continuous g) (r : ℝ) :
    MeasurableSet (confirms Y g r) := by
  have he : {q : (Y × List A) × Z | q.2 ∈ g '' cylinder q.1.2} =
      ⋃ s : List A, {q : (Y × List A) × Z | q.1.2 = s ∧ q.2 ∈ g '' cylinder s} := by
    ext q
    simp
  have hm : MeasurableSet {q : (Y × List A) × Z | q.2 ∈ g '' cylinder q.1.2} := by
    rw [he]
    exact MeasurableSet.iUnion fun s ↦
      (measurable_fst.snd (measurableSet_singleton s)).inter
        (measurable_snd ((cylinder_closed s).isCompact.image hg).isClosed.measurableSet)
  exact (measurable_fst.snd (show MeasurableSet (wide g r)ᶜ from trivial)).inter hm

variable [SecondCountableTopology Z]

def far (r : ℝ) (z : Z × Z) : ℝ≥0∞ :=
  {t : Z × Z | r < dist t.1 t.2}.indicator 1 z

omit [StandardBorelSpace Z] [Nonempty Z] in
lemma far_map (r : ℝ) : Measurable (far (Z := Z) r) :=
  measurable_one.indicator (measurableSet_lt measurable_const (measurable_fst.dist measurable_snd))

omit [TopologicalSpace A] [T2Space A] [CompactSpace A] [Finite A] [MeasurableSingletonClass A]
  [StandardBorelSpace Y] [Nonempty Y] in
lemma far_price (hv : Measurable v)
    {d R : ℝ≥0∞} (hd : d ≠ ∞) (hr : R ≠ ∞)
    (h : log (1:ℕ) + tariff 1 / (1:ℕ) ≤ d.toReal * R.toReal +
      tariff 1 * (dispersion (iid p) v g (event
        {q : Y × (Z × Z) | dist q.2.1 q.2.2 ≤ r})).toReal) :
    ENNReal.ofReal (2 * log 2) * dispersion (iid p) v g (fun y ↦ far r y.2) ≤ d * R := by
  let E := {q : Y × (Z × Z) | dist q.2.1 q.2.2 ≤ r}
  have he : MeasurableSet E :=
    measurableSet_le (measurable_snd.fst.dist measurable_snd.snd) measurable_const
  have hf : (fun y : Y × (Z × Z) ↦ far r y.2) = event Eᶜ := by
    funext q
    simp only [event,far,indicator,E,mem_compl_iff,mem_setOf_eq,not_le]
    rfl
  rw [hf,success he.compl]
  apply price_failure he hv (ENNReal.mul_ne_top hd hr)
  rw [ENNReal.toReal_mul]
  exact h

end FlagRecovery.Erasure
end

/-! ### ObserverUpper -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address FlagRecovery.Stopped
open PairCost FlagRecovery.Polygon

variable {A Z Y : Type*} [Finite A] [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {g : (ℕ → A) → Z} {v : (ℕ → A) → Y} {r : ℝ}
    {p : Measure A} [IsProbabilityMeasure p]

variable [Nonempty A]

/-- The sum uses each obstructing word at its own length. It includes
the empty word if the whole image is too large. -/
def price (p : Measure A) [IsProbabilityMeasure p]
    (g : (ℕ → A) → Z) (r : ℝ) [Fintype (wide g r)] : ℝ≥0∞ :=
  ∑ i : wide g r, iid p (cylinder i.val)

omit [TopologicalSpace A] [T2Space A] [CompactSpace A] [Nonempty A]
  [Finite A] [MeasurableSingletonClass A] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [StandardBorelSpace Z] [Nonempty Z] in
lemma price_ne_top [Fintype (wide g r)] : price p g r ≠ ∞ := by
  unfold price
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _

theorem upper [Fintype (wide g r)] (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hg : Continuous g) (hm : Measurable g)
    {F : A × Z → Z} (hf : Measurable F)
    (he : ∀ᵐ w ∂iid p, g w = F (w 0,g (tailSeq 1 w)))
    (hd : excess (iid p) v (fun w ↦ w 0) g ≠ ∞) :
    ENNReal.ofReal (2 * log 2) * dispersion (iid p) v g (fun y ↦ far r y.2) ≤
      excess (iid p) v (fun w ↦ w 0) g * price p g r := by
  let E := {q : Y × (Z × Z) | dist q.2.1 q.2.2 ≤ r}
  have hE : MeasurableSet E :=
    measurableSet_le (measurable_snd.fst.dist measurable_snd.snd) measurable_const
  obtain ⟨u,hu⟩ := choose_tapes g r
  have hwork (l : ℕ) : (scanner (wide g r)).work (iid p)
      (tailSeq 1) (fun w ↦ w 0) l [] ≤ price p g r := by
    refine (scan_price (n := fun i : wide g r ↦ i.val.length) (u := u) p
      (fun s hs ↦ ⟨⟨s,hs⟩,hu _⟩) l).trans ?_
    exact le_of_eq <| Finset.sum_congr rfl fun i _ ↦ by
      rw [← cylinder_start,hu i]
  apply far_price D.observable hd price_ne_top
  refine (scanner (wide g r)).agreement D (first_independent p) hm
    (hf.comp (measurable_fst.snd.prodMk measurable_snd)) (he.mono fun _ h ↦ h.symm)
    hd price_ne_top hwork hE (confirms_event hg r) ?_ ?_ 1 (by decide)
  · rintro y s z t ⟨hs,x,hx,rfl⟩ ⟨_,w,hw,rfl⟩
    exact le_of_not_gt fun hz ↦ hs ⟨x,hx,w,hw,hz⟩
  intro n
  exact ae_of_all _ fun w hn ↦ ⟨hn,w,scan_record _ _ _,rfl⟩

end FlagRecovery.Erasure
end
