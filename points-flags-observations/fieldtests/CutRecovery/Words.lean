import CutRecovery.Borders
import CutRecovery.Propagation

/-! # Passing from actual word and tail data to a two-sample bound -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.CutRecovery


section Stage

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {μ : Measure Ω}
    {b : Ω → B} {F : Ω → Frame n}
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost
variable {C W V : Type*} [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    {k h i j : Fin n}

/-- The input for a length of word. K and s come from the word and
the reference contained in the coarse report. V retains the extra tail
readings used to bound concentration. -/
structure Stage (n : ℕ) (Ω B C W V : Type*) [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V] where
  report : B → C
  word : Ω → W
  extra : Ω → V
  K : C × W → Frame n
  s : C × W → Fin n → ℝ
  tail : Ω → Frame n
  S : Sizes
  good : Set Ω
  report_m : Measurable report
  word_m : Measurable word
  extra_m : Measurable extra
  wordFrame : BorelFrame K
  good_m : MeasurableSet good

namespace Stage
variable (P : Stage n Ω B C W V) (hb : Measurable b) (hf : BorelFrame F)
    (Z : Readout μ b F h.val)

def key (b : Ω → B) (x : Ω) := (P.report (b x),P.word x)

def Aligned (b : Ω → B) (F : Ω → Frame n) (k h : Fin n) : Prop :=
  ∀ x ∈ P.good, Approx (F x) (P.K (P.key b x)) (P.tail x) (P.s (P.key b x)) k h P.S

def strip (hb : Measurable b) (hf : BorelFrame F)
    (Z : Readout μ b F h.val) (k i j : Fin n) : Trial Ω B C W V where
  report := P.report
  word := P.word
  extra := P.extra
  pivot := fun z ↦ Z.graph z h k
  target := fun z ↦ Z.graph z i j
  slope := fun p ↦ direction (P.K p) k h i j
  offset := fun p ↦ proj (P.K p) h.val i j - direction (P.K p) k h i j * proj (P.K p) h.val h k
  tail := fun x ↦ (P.tail x).val h k
  good := P.good ∩ Z.correct
  report_m := P.report_m
  word_m := P.word_m
  extra_m := P.extra_m
  pivot_m := Z.reads _ _
  target_m := Z.reads _ _
  slope_m := (P.wordFrame i h).mul (P.wordFrame.inverse k j)
  offset_m := (proj_m P.wordFrame _ i j).sub
    (((P.wordFrame i h).mul (P.wordFrame.inverse k j)).mul (proj_m P.wordFrame _ h k))
  good_m := P.good_m.inter (Z.good hb hf)

lemma discard (k i j : Fin n) :
    μ.real (P.strip hb hf Z k i j).goodᶜ = μ.real P.goodᶜ := by
  unfold Measure.real
  congr 1
  apply measure_congr
  filter_upwards [Z.sound] with x hx
  have hx' : x ∈ Z.correct := hx
  change (x ∈ (P.good ∩ Z.correct)ᶜ) = (x ∈ P.goodᶜ)
  simp only [mem_compl_iff,mem_inter_iff,hx',and_true]

lemma fits {δ : ℝ} (hk : k.val + 1 = h.val) (he : Edge k h i j)
    (ha : P.Aligned b F k h) (hd : P.S.angle n ≤ δ) :
    (P.strip hb hf Z k i j).Fits b (fun x ↦ direction (F x) k h i j)
      δ (P.S.width n) := by
  rintro x ⟨hx,hx'⟩
  have H := ha x hx
  refine ⟨(H.prefer he).trans hd,?_⟩
  change Z.graph (b x) = proj (F x) h.val at hx'
  simp only [Trial.pass,strip,hx']
  exact H.narrow hk he
end Stage

end Stage

section Enumeration

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {μ : Measure Ω}
    {b : Ω → B} {F : Ω → Frame n}
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost
variable {C W V : Type*} [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    {k h i j : Fin n}

namespace Stage
variable (P : Stage n Ω B C W V) (hb : Measurable b) (hf : BorelFrame F)
    (Z : Readout μ b F h.val)

/-- The report may vary inside a fibre, but the word matrix and its
diagonal are determined there. The bound is on possible coarse replies. -/
def Short (b : Ω → B) (L : ℝ) (v : V) : Prop :=
  (∃ A : Finset C, (A.card:ℝ) ≤ exp L ∧
    ∀ x ∈ P.good, P.extra x = v → P.report (b x) ∈ A) ∧
  ∀ x ∈ P.good, P.extra x = v → ∀ y ∈ P.good, P.extra y = v →
    P.K (P.key b x) = P.K (P.key b y) ∧ P.s (P.key b x) = P.s (P.key b y)

lemma chart (hk : k.val + 1 = h.val) (i j : Fin n) (ha : P.Aligned b F k h)
    {L : ℝ} {v : V} (hs : P.Short b L v) :
    (P.strip hb hf Z k i j).Chart b P.S.a (ENNReal.ofReal (exp L)) v := by
  obtain ⟨⟨A,hl,hy⟩,hp⟩ := hs
  have hc : (A.card:ℝ≥0∞) ≤ ENNReal.ofReal (exp L) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hl
  refine ⟨A,?_⟩
  by_cases hv : ∃ x ∈ P.good, P.extra x = v
  · obtain ⟨x,hx,hv⟩ := hv
    let D := P.key b x
    let R := P.K D
    let G := direction R k h i j
    refine ⟨proj R h.val h k,P.s D h / P.s D k,proj R h.val i j - G * proj R h.val h k,
      G,hc,(ha x hx).floor,?_⟩
    rintro y ⟨ht,ht'⟩ he
    obtain ⟨hm,hs⟩ := hp y ht he x hx hv
    change Z.graph (b y) = proj (F y) h.val at ht'
    have hm' : P.K (P.key b y) = R := hm
    have hs' : P.s (P.key b y) = P.s D := hs
    have hz := (ha y ht).toJoin.anchor_eq (ha y ht).start hk
    rw [hm',hs'] at hz
    refine ⟨hy y ht he,?_,?_,?_⟩
    · change Z.graph (b y) h k = _
      rw [ht']
      exact hz
    · change proj (P.K (P.key b y)) h.val i j -
        direction (P.K (P.key b y)) k h i j * proj (P.K (P.key b y)) h.val h k = _
      rw [hm']
    change direction (P.K (P.key b y)) k h i j = _
    rw [hm']
  refine ⟨0,P.S.a,0,0,hc,le_abs_self _,?_⟩
  exact fun x hx he ↦ (hv ⟨x,hx.1,he⟩).elim
end Stage

end Enumeration

section Regular

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {μ : Measure Ω}
    {b : Ω → B} {F : Ω → Frame n}
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost
variable {C W V : Type*} [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    {k h i j : Fin n}

namespace Stage
variable (P : Stage n Ω B C W V) (hb : Measurable b) (hf : BorelFrame F)
    (Z : Readout μ b F h.val)

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace C]
    [StandardBorelSpace V] [StandardBorelSpace B] [Nonempty B] {δ ρ L J R : ℝ}

/-- Hypotheses on the walk at a single scale. No conditional statement
about a pair of flags or a proposed decoder appears among these inputs. -/
structure Regular (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Ω → B) (F : Ω → Frame n)
    (k h : Fin n) (δ ρ L J R : ℝ) : Prop where
  align : P.Aligned b F k h
  angle : P.S.angle n ≤ δ
  radius : 0 ≤ ρ
  width : 2 * P.S.width n ≤ ρ * (δ * P.S.a)
  labels : ∀ᵐ z ∂μ.map P.extra, P.Short b L z
  spread : ∀ᵐ z ∂μ.map P.extra, ∀ y : ℝ,
    posterior μ P.extra id z {x ∈ P.good | |(P.tail x).val h k - y| ≤ ρ} ≤ ENNReal.ofReal (exp (-J))
  cost : excess μ (P.report ∘ b) P.word b ≤ ENNReal.ofReal R
  nonneg : 0 ≤ R
  room : L < J

omit [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace C] [StandardBorelSpace V] in
lemma bounds (hk : k.val + 1 = h.val) (he : Edge k h i j) (hd : 0 < δ)
    (hr : P.Regular μ b F k h δ ρ L J R) :
    (P.strip hb hf Z k i j).Bounds μ b (fun x ↦ direction (F x) k h i j) δ
      (P.S.width n) P.S.a ρ L J R := by
  refine ⟨hd,P.S.pos,hr.radius,hr.width,P.fits hb hf Z hk he hr.align hr.angle,
    ?_,?_,hr.cost,hr.nonneg,hr.room⟩
  · filter_upwards [hr.labels] with v hv
    exact P.chart hb hf Z hk i j hr.align hv
  change ∀ᵐ z ∂μ.map P.extra, ∀ y : ℝ, posterior μ P.extra id z
    {x ∈ P.good ∩ Z.correct | |(P.tail x).val h k - y| ≤ ρ} ≤ ENNReal.ofReal (exp (-J))
  filter_upwards [hr.spread] with v hv
  intro y
  apply le_trans _ (hv y)
  exact measure_mono fun _ hx ↦ ⟨hx.1.1,hx.2⟩

include hf in
lemma cost_estimate (hk : k.val+1 = h.val) (he : Edge k h i j) (hd : 0 < δ)
    (hv : Visible μ b F h.val) (hr : P.Regular μ b F k h δ ρ L J R) :
    (redraw μ hb id).real
      {p | 3 * δ ≤ |direction (F p.1) k h i j - direction (F p.2) k h i j|} ≤
        2 * μ.real P.goodᶜ + (R + log 2) / (J - L) := by
  obtain ⟨Z⟩ := hv.reader
  have hl := Trial.estimate hb (P.bounds hb hf Z hk he hd hr)
  rw [P.discard hb hf Z] at hl
  exact hl

end Stage

end Regular

end LocalTest.Masked.CutRecovery
end
