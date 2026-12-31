import CutRecovery.Sampling

/-! # A finite-scale test and a measurable angular reading -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.CutRecovery


section Lines

/-- The centre is fixed as soon as the two lines and the first
parametrization of the pivot are known. The scale may have either sign. -/
def center (p r d a d' a' : ℝ) := (a' - a - (d - d') * p) / ((d - d') * r)

theorem strips {p r d a d' a' z u y δ m ε ρ : ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hr : m ≤ |r|) (hρ : 0 ≤ ρ)
    (he : 2 * ε ≤ ρ * (δ * m)) (hd : δ ≤ |d - d'|)
    (hz : z = p + r * y) (h : |u - (a + d * z)| ≤ ε)
    (h' : |u - (a' + d' * z)| ≤ ε) :
    |y - center p r d a d' a'| ≤ ρ := by
  have hg : δ * m ≤ |(d - d') * r| := by
    rw [abs_mul]
    exact mul_le_mul hd hr hm.le (abs_nonneg _)
  have hp := (mul_pos hδ hm).trans_le hg
  have hn := abs_pos.mp hp
  apply le_of_mul_le_mul_right _ hp
  have hsub : (y - center p r d a d' a') * ((d - d') * r) =
      (u - (a' + d' * z)) - (u - (a + d * z)) := by
    rw [center,sub_mul,div_mul_cancel₀ _ hn,hz]
    ring
  rw [← abs_mul,hsub]
  apply (abs_sub _ _).trans
  exact (add_le_add h' h).trans ((two_mul ε).symm.le.trans
    (he.trans (mul_le_mul_of_nonneg_left hg hρ)))

end Lines

section Strips

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω B C W V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {d : Ω → ℝ}

/-- One experiment. A prefix and a coarse report determine a strip.
The first auxiliary record may contain extra tail coordinates.
Only the pivot and target must be known from the full report. -/
structure Trial (Ω B C W V : Type*) [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V] where
  report : B → C
  word : Ω → W
  extra : Ω → V
  pivot : B → ℝ
  target : B → ℝ
  slope : C × W → ℝ
  offset : C × W → ℝ
  tail : Ω → ℝ
  good : Set Ω
  report_m : Measurable report
  word_m : Measurable word
  extra_m : Measurable extra
  pivot_m : Measurable pivot
  target_m : Measurable target
  slope_m : Measurable slope
  offset_m : Measurable offset
  good_m : MeasurableSet good

namespace Trial
variable (T : Trial Ω B C W V)

def key (b : Ω → B) (x : Ω) := (T.report (b x),T.word x)
def pass (ε : ℝ) (z : B) (w : W) : Prop :=
  |T.target z - (T.offset (T.report z,w) + T.slope (T.report z,w) * T.pivot z)| ≤ ε

def test (b : Ω → B) (δ ε : ℝ) :=
  {p : Ω × W | p.1 ∈ T.good ∧
    δ ≤ |T.slope (T.key b p.1) - T.slope (T.report (b p.1),p.2)| ∧
    T.pass ε (b p.1) p.2}

lemma test_m (hb : Measurable b) (δ ε : ℝ) : MeasurableSet (T.test b δ ε) := by
  have h1 : Measurable (Prod.fst : Ω × W → Ω) := measurable_fst
  have hz := hb.comp h1
  have h := ((T.report_m.comp hb).prodMk T.word_m).comp h1
  have h' := (T.report_m.comp hz).prodMk measurable_snd
  have ha : Measurable (fun r : ℝ ↦ |r|) := continuous_abs.measurable
  exact (measurable_fst T.good_m).inter
    ((measurableSet_le measurable_const (ha.comp ((T.slope_m.comp h).sub (T.slope_m.comp h')))).inter
      (measurableSet_le (ha.comp ((T.target_m.comp hz).sub
        ((T.offset_m.comp h').add ((T.slope_m.comp h').mul (T.pivot_m.comp hz)))))
          measurable_const))

/-- The direction error is only needed for the true samples.
The competing word in the test needs no hidden tail. -/
def Fits (b : Ω → B) (d : Ω → ℝ) (δ ε : ℝ) : Prop :=
  ∀ x ∈ T.good, |d x - T.slope (T.key b x)| ≤ δ ∧ T.pass ε (b x) (T.word x)

/-- A strip and an exact pivot parametrization are constant over the
first record on the good set. No enumeration or selection is part of this input. -/
def Chart (b : Ω → B) (m : ℝ) (l : ℝ≥0∞) (v : V) : Prop :=
  ∃ (F : Finset C) (p r a s : ℝ), F.card ≤ l ∧ m ≤ |r| ∧
    ∀ x ∈ T.good, T.extra x = v →
      T.report (b x) ∈ F ∧ T.pivot (b x) = p + r * T.tail x ∧
      T.offset (T.key b x) = a ∧ T.slope (T.key b x) = s

end Trial

end Strips

section SectionBound

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω B C W V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {d : Ω → ℝ}

namespace Trial

variable {T : Trial Ω B C W V} {δ ε m ρ : ℝ} {l α : ℝ≥0∞}
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace V]

/-- The law is restricted to good outcomes but never renormalized. -/
def Spread (T : Trial Ω B C W V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : ℝ) (α : ℝ≥0∞) : Prop :=
  ∀ᵐ v ∂μ.map T.extra, ∀ y : ℝ,
    posterior μ T.extra id v {x ∈ T.good | |T.tail x - y| ≤ ρ} ≤ α

theorem listed (hf : T.Fits b d δ ε)
    (hδ : 0 < δ) (hm : 0 < m) (hρ : 0 ≤ ρ) (he : 2 * ε ≤ ρ * (δ * m))
    (hc : ∀ᵐ v ∂μ.map T.extra, T.Chart b m l v)
    (hs : T.Spread μ ρ α) :
    Listed μ T.extra (T.report ∘ b) (T.test b δ ε) l α := by
  filter_upwards [hc,hs,Typical.posterior_here μ T.extra_m] with v hv h hz
  obtain ⟨F,p,r,a,s,hl,hr,hv⟩ := hv
  refine ⟨F,hl,?_,?_⟩
  · filter_upwards [hz] with x hx
    exact fun _ hx' ↦ (hv x hx'.1 hx).1
  intro i _ w
  apply le_trans _ (h (center p r s a (T.slope (i,w)) (T.offset (i,w))))
  apply measure_mono_ae
  filter_upwards [hz] with x hx
  rintro ⟨⟨hg,hd,ht⟩,hi⟩
  change T.report (b x) = i at hi
  obtain ⟨_,hp,ha,h1⟩ := hv x hg hx
  have h2 : |T.target (b x) - (T.offset (T.key b x) + T.slope (T.key b x) *
      T.pivot (b x))| ≤ ε := (hf x hg).2
  rw [ha,h1] at h2
  change δ ≤ |T.slope (T.key b x) - T.slope (T.report (b x),w)| at hd
  rw [h1,hi] at hd
  change T.pass ε (b x) w at ht
  rw [pass,hi] at ht
  exact ⟨hg,strips hδ hm hr hρ he hd hp h2 ht⟩

end Trial

end SectionBound

section TrueTest

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω B C W V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {d : Ω → ℝ}

namespace Trial
variable {T : Trial Ω B C W V} {δ ε : ℝ}

lemma both (hf : T.Fits b d δ ε) {x y : Ω} (hx : x ∈ T.good) (hy : y ∈ T.good)
    (hb : b y = b x) (hd : 3 * δ ≤ |d x - d y|) :
    (x,T.word y) ∈ T.test b δ ε := by
  obtain ⟨h1,_⟩ := hf x hx
  obtain ⟨h2,ht⟩ := hf y hy
  refine ⟨hx,?_,show T.pass ε (b x) (T.word y) from hb ▸ ht⟩
  have h₁ := abs_sub_le (d x) (T.slope (T.key b x)) (d y)
  have h₂ := abs_sub_le (T.slope (T.key b x)) (T.slope (T.key b y)) (d y)
  rw [abs_sub_comm (T.slope (T.key b y))] at h₂
  have h : δ ≤ |T.slope (T.key b x) - T.slope (T.key b y)| := by
    linarith only [h₁,h₂,h1,h2,hd]
  rw [show T.key b y = (T.report (b x),T.word y) by rw [key,hb]] at h
  exact h

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace B]
    [StandardBorelSpace W] [Nonempty W]

theorem twin_test (hb : Measurable b) (hf : T.Fits b d δ ε) :
    (redraw μ hb id).real {p | 3 * δ ≤ |d p.1 - d p.2|} ≤
      2 * μ.real T.goodᶜ + (redraw μ hb T.word).real (T.test b δ ε) := by
  let P := redraw μ hb id
  let U : Set (Ω × Ω) := Prod.fst ⁻¹' T.goodᶜ
  let V' : Set (Ω × Ω) := Prod.snd ⁻¹' T.goodᶜ
  let Z := Prod.map id T.word ⁻¹' T.test b δ ε
  have hE : {p | 3 * δ ≤ |d p.1 - d p.2|} ≤ᵐ[P] (U ∪ V' ∪ Z : Set (Ω × Ω)) := by
    filter_upwards [shared hb] with p hp
    intro h
    by_cases hx : p.1 ∈ T.good
    · by_cases hy : p.2 ∈ T.good
      · exact Or.inr (both hf hx hy hp h)
      exact Or.inl (Or.inr hy)
    exact Or.inl (Or.inl hx)
  have hl : μ.real T.goodᶜ = P.real U := by
    unfold Measure.real
    conv_lhs => rw [← (left_law (μ := μ) hb).map_eq,Measure.map_apply measurable_fst T.good_m.compl]
  have hr : μ.real T.goodᶜ = P.real V' := by
    unfold Measure.real
    conv_lhs => rw [← (right_law (μ := μ) hb).map_eq,Measure.map_apply measurable_snd T.good_m.compl]
  have hz : (redraw μ hb T.word).real (T.test b δ ε) = P.real Z := by
    unfold Measure.real
    rw [← project hb T.word_m,Measure.map_apply (measurable_id.prodMap T.word_m) (T.test_m hb δ ε)]
  rw [two_mul,hz]
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hE)).trans
  refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
  exact (measureReal_union_le _ _).trans_eq (congrArg₂ (· + ·) hl hr).symm

end Trial

end TrueTest

section FiniteCost

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω B C W V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {d : Ω → ℝ}

namespace Trial

variable {T : Trial Ω B C W V} {δ ε m ρ : ℝ} {l α : ℝ≥0∞}
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace V]

variable [StandardBorelSpace C] [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace B] [Nonempty B] {L K R : ℝ}

/-- A single good event for one sample. Probabilities in the spread
assumption use the full posterior before deletion. Logarithms are natural. -/
structure Bounds (T : Trial Ω B C W V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b : Ω → B) (d : Ω → ℝ) (δ ε m ρ L K R : ℝ) : Prop where
  threshold : 0 < δ
  lower : 0 < m
  radius : 0 ≤ ρ
  thin : 2 * ε ≤ ρ * (δ * m)
  fits : T.Fits b d δ ε
  charts : ∀ᵐ v ∂μ.map T.extra, T.Chart b m (ENNReal.ofReal (exp L)) v
  spread : T.Spread μ ρ (ENNReal.ofReal (exp (-K)))
  information : excess μ (T.report ∘ b) T.word b ≤ ENNReal.ofReal R
  cost : 0 ≤ R
  room : L < K

theorem coarse (hb : Measurable b) (H : T.Bounds μ b d δ ε m ρ L K R) :
    (redraw μ (T.report_m.comp hb) T.word).real (T.test b δ ε) ≤ exp (L-K) := by
  letI := upgradeStandardBorel C
  have h := listed H.fits H.threshold H.lower H.radius H.thin H.charts H.spread
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).mp
  rw [sub_eq_add_neg,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  exact average (posterior μ (T.report ∘ b) T.word) T.extra_m
    (T.report_m.comp hb) (T.test_m hb δ ε) h

/-- No limit is needed. Nonconcentration of the true slope given b
forces information loss at this very scale. -/
theorem estimate (hb : Measurable b) (H : T.Bounds μ b d δ ε m ρ L K R) :
    (redraw μ hb id).real {p | 3 * δ ≤ |d p.1 - d p.2|} ≤
      2 * μ.real T.goodᶜ + (R + log 2) / (K-L) := by
  apply (twin_test (μ := μ) hb H.fits).trans
  refine add_le_add le_rfl (Typical.binary_bound (T.test_m hb δ ε) H.cost ?_
    (coarse hb H) H.room)
  rw [comparison hb T.report_m T.word_m]
  exact H.information

end Trial

end FiniteCost

section Concentration

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω B C W V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {d : Ω → ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- This is the conclusion to check separately at each angular resolution. -/
def NoGap (μ : Measure Ω) [IsProbabilityMeasure μ] (hb : Measurable b)
    (d : Ω → ℝ) (δ : ℝ) : Prop :=
  (redraw μ hb id).real {p | 3 * δ ≤ |d p.1 - d p.2|} = 0

theorem read_slope (hb : Measurable b) (hd : Measurable d)
    (h : ∀ δ : ℝ, 0 < δ → NoGap μ hb d δ) :
    ∃ f : B → ℝ, Measurable f ∧ ∀ᵐ x ∂μ, f (b x) = d x := by
  have hn : ∀ᵐ p ∂redraw μ hb id, ∀ n : ℕ,
      ¬ 3 * (1 / (↑n + 1)) ≤ |d p.1 - d p.2| := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    simp only [not_not]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (h _ (by positivity))
  refine ⟨_,measurable_decode hd,read_of_twins hb ?_⟩
  filter_upwards [hn] with p hp
  by_contra h'
  have hs : 0 < |d p.1 - d p.2| / 3 := div_pos
    (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h'))) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hs
  exact hp n (by linarith only [hn])

/-- The growth in precision only has to dominate the information and the
log of the number of coarse replies in aggregate. -/
theorem noGap_of_rate [StandardBorelSpace B] [Nonempty B]
    {C W V : ℕ → Type*} [∀ n, MeasurableSpace (C n)] [∀ n, MeasurableSpace (W n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, StandardBorelSpace (C n)]
    [∀ n, StandardBorelSpace (W n)] [∀ n, Nonempty (W n)] [∀ n, StandardBorelSpace (V n)]
    {T : ∀ n, Trial Ω B (C n) (W n) (V n)} {δ : ℝ} {ε m ρ L K R : ℕ → ℝ}
    (hb : Measurable b)
    (h : ∀ᶠ n in atTop, (T n).Bounds μ b d δ (ε n) (m n) (ρ n) (L n) (K n) (R n))
    (hgood : Tendsto (fun n ↦ μ.real (T n).goodᶜ) atTop (𝓝 0))
    (hgap : Tendsto (fun n ↦ K n - L n) atTop atTop)
    (hr : Tendsto (fun n ↦ R n / (K n - L n)) atTop (𝓝 0)) :
    NoGap μ hb d δ := by
  have hc : Tendsto (fun n ↦ log 2 / (K n - L n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hgap
  have hz := (hgood.const_mul 2).add (hr.add hc)
  rw [mul_zero,zero_add,zero_add] at hz
  refine le_antisymm (ge_of_tendsto hz ?_) measureReal_nonneg
  filter_upwards [h] with n hn
  simpa only [add_div] using Trial.estimate hb hn

end Concentration

end LocalTest.Masked.CutRecovery
end
