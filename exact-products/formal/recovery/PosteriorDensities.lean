import ConditionalPairs
import PairEnsembles

/-! ### ChannelCost -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {μ : Measure X} {ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
lemma real_integrals {f : X → ℝ≥0∞} (hf : Measurable f) (h : (∫⁻ x, f x ∂μ) ≠ ∞) :
    Integrable (fun x ↦ (f x).toReal) μ ∧
      (∫ x, (f x).toReal ∂μ) = (∫⁻ x, f x ∂μ).toReal :=
  ⟨integrable_toReal_of_lintegral_ne_top hf.aemeasurable h,
    integral_toReal hf.aemeasurable (ae_lt_top hf h)⟩

lemma real_row {f : S → ℝ≥0∞} (hf : Measurable f)
    (h : (∫⁻ s, f s ∂ν) = 1) (hi : (∫⁻ s, PairCost.loss (f s) ∂ν) ≠ ∞) :
    let r := fun s ↦ (f s).toReal
    Integrable r ν ∧ (∫ s, r s ∂ν) = 1 ∧
    Integrable (fun s ↦ negMulLog (r s)) ν ∧
    loss ν r = (∫⁻ s, PairCost.loss (f s) ∂ν).toReal := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := real_integrals hf (h.trans_ne ENNReal.one_ne_top)
  rw [h, ENNReal.toReal_one] at h₂
  obtain ⟨h₃,h₄⟩ := real_integrals (PairCost.measurable_loss.comp hf) hi
  have e : (fun s ↦ negMulLog (f s).toReal) = fun s ↦
      (1 - (f s).toReal) - (PairCost.loss (f s)).toReal := by
    funext s
    rw [PairCost.loss, ENNReal.toReal_ofReal (klFun_nonneg ENNReal.toReal_nonneg)]
    unfold negMulLog klFun
    ring
  have h₅ : Integrable (fun s ↦ 1 - (f s).toReal) ν := (integrable_const _).sub h₁
  refine ⟨h₁,h₂,e.symm ▸ h₅.sub h₃,?_⟩
  unfold loss
  simp only [Function.comp_apply] at h₃ h₄
  rw [e, integral_sub h₅ h₃, integral_sub (integrable_const _) h₁, h₂]
  simpa using h₄

structure Channel (μ : Measure X) (ν : Measure S) (ρ : S → X → ℝ≥0∞) : Prop where
  measurable : Measurable (Function.uncurry ρ)
  forward : ∀ᵐ s ∂ν, (∫⁻ x, ρ s x ∂μ) = 1
  reverse : ∀ᵐ x ∂μ, (∫⁻ s, ρ s x ∂ν) = 1

def densityCost (μ : Measure X) (ν : Measure S) (ρ : S → X → ℝ≥0∞) :=
  ∫⁻ s, ∫⁻ x, PairCost.loss (ρ s x) ∂μ ∂ν

def realDensity (ρ : S → X → ℝ≥0∞) (x : X) (s : S) := (ρ s x).toReal

variable {ρ : S → X → ℝ≥0∞}

lemma Channel.loss_identity (D : Channel μ ν ρ) (hi : densityCost μ ν ρ ≠ ∞) :
    Integrable (fun x ↦ loss ν (realDensity ρ x)) μ ∧
    (∫ x, loss ν (realDensity ρ x) ∂μ) = (densityCost μ ν ρ).toReal ∧
    ∀ᵐ x ∂μ, Integrable (realDensity ρ x) ν ∧
      (∫ s, realDensity ρ x s ∂ν) = 1 ∧
      Integrable (fun s ↦ negMulLog (realDensity ρ x s)) ν := by
  let f := fun s x ↦ PairCost.loss (ρ s x)
  have hf : Measurable (Function.uncurry f) := PairCost.measurable_loss.comp D.measurable
  have he : densityCost μ ν ρ = ∫⁻ x, ∫⁻ s, f s x ∂ν ∂μ :=
    lintegral_lintegral_swap (f := f) hf.aemeasurable
  rw [he] at hi ⊢
  have hm := hf.lintegral_prod_left (μ := ν)
  have hr := real_integrals hm hi
  have hs : ∀ᵐ x ∂μ, Integrable (realDensity ρ x) ν ∧
      (∫ s, realDensity ρ x s ∂ν) = 1 ∧
      Integrable (fun s ↦ negMulLog (realDensity ρ x s)) ν ∧
      loss ν (realDensity ρ x) = (∫⁻ s, f s x ∂ν).toReal := by
    filter_upwards [D.reverse,ae_lt_top hm hi] with x hx h
    exact real_row (f := fun s ↦ ρ s x) (D.measurable.comp measurable_prodMk_right) hx h.ne
  have hac : (fun x ↦ loss ν (realDensity ρ x)) =ᵐ[μ]
      (fun x ↦ (∫⁻ s, f s x ∂ν).toReal) := hs.mono fun _ h ↦ h.2.2.2
  exact ⟨hr.1.congr hac.symm,(integral_congr_ae hac).trans hr.2,
    hs.mono fun _ h ↦ ⟨h.1,h.2.1,h.2.2.1⟩⟩

end FlagRecovery.Polygon
end

/-! ### ChannelWeights -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {μ : Measure X} {ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {ρ : S → X → ℝ≥0∞} {c : X × X → ℝ≥0∞}

def weighted (μ : Measure X) (ν : Measure S) (ρ : S → X → ℝ≥0∞)
    (c : X × X → ℝ≥0∞) :=
  ∫⁻ s, ∫⁻ z, ρ s z.1 * ρ s z.2 * c z ∂μ.prod μ ∂ν

def pairWeight (ν : Measure S) (ρ : S → X → ℝ≥0∞) (z : X × X) :=
  ∫⁻ s, ρ s z.1 * ρ s z.2 ∂ν

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma Channel.pair_measurable (D : Channel μ ν ρ) :
    Measurable (fun u : S × (X × X) ↦ ρ u.1 u.2.1 * ρ u.1 u.2.2) :=
  (D.measurable.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (D.measurable.comp (measurable_fst.prodMk measurable_snd.snd))

lemma Channel.weighted_eq (D : Channel μ ν ρ) (hc : Measurable c) :
    weighted μ ν ρ c = ∫⁻ z, pairWeight ν ρ z * c z ∂μ.prod μ := by
  let f := fun s (z : X × X) ↦ ρ s z.1 * ρ s z.2 * c z
  have hf : Measurable (Function.uncurry f) := D.pair_measurable.mul (hc.comp measurable_snd)
  refine (lintegral_lintegral_swap (f := f) hf.aemeasurable).trans ?_
  apply lintegral_congr
  intro z
  exact lintegral_mul_const _ (D.pair_measurable.comp measurable_prodMk_right)

lemma Channel.normalized (D : Channel μ ν ρ) :
    (∫⁻ z, pairWeight ν ρ z ∂μ.prod μ) = 1 := by
  have h := D.weighted_eq (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [weighted, mul_one] at h
  rw [← h]
  have he : (∫⁻ s, ∫⁻ z, ρ s z.1 * ρ s z.2 ∂μ.prod μ ∂ν) = ∫⁻ _s, 1 ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [D.forward] with s hs
    have hr : Measurable (ρ s) := D.measurable.comp measurable_prodMk_left
    rw [lintegral_prod (fun z : X × X ↦ ρ s z.1 * ρ s z.2) ((hr.comp measurable_fst).mul (hr.comp measurable_snd)).aemeasurable]
    simp only [lintegral_const_mul _ hr, hs, mul_one]
  simpa using he

lemma Channel.edges (D : Channel μ ν ρ) :
    ∀ᵐ z ∂μ.prod μ, Integrable (fun s ↦ realDensity ρ z.1 s * realDensity ρ z.2 s) ν ∧
      (∫ s, realDensity ρ z.1 s * realDensity ρ z.2 s ∂ν) = (pairWeight ν ρ z).toReal := by
  have hm : Measurable (pairWeight ν ρ) :=
    Measurable.lintegral_prod_left (f := fun s (z : X × X) ↦ ρ s z.1 * ρ s z.2) D.pair_measurable
  filter_upwards [ae_lt_top hm (D.normalized.trans_ne ENNReal.one_ne_top)] with z hz
  have he := real_integrals (μ := ν) (f := fun s ↦ ρ s z.1 * ρ s z.2)
    (D.pair_measurable.comp measurable_prodMk_right) hz.ne
  simp only [realDensity, pairWeight, ENNReal.toReal_mul] at he ⊢
  exact he

lemma Channel.rows (D : Channel μ ν ρ) (hi : densityCost μ ν ρ ≠ ∞) :
    Rows μ ν (realDensity ρ) :=
  ⟨fun _ _ ↦ ENNReal.toReal_nonneg,(D.loss_identity hi).2.2,
    D.edges.mono fun _ h ↦ h.1,(D.loss_identity hi).1⟩

lemma finite_average {c : X → ℝ≥0∞} (hc : ∀ z, c z ≤ 1) :
    (∫⁻ z, c z ∂μ) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono hc).trans (by simp))

lemma Channel.bounded (D : Channel μ ν ρ) (hc : Measurable c) (hl : ∀ z, c z ≤ 1) :
    weighted μ ν ρ c ≠ ∞ := by
  rw [D.weighted_eq hc]
  exact ne_top_of_le_ne_top (D.normalized.trans_ne ENNReal.one_ne_top)
    (lintegral_mono fun z ↦ show pairWeight ν ρ z * c z ≤ pairWeight ν ρ z from
      (mul_le_mul_right (hl z) _).trans (by simp))

lemma Channel.pair_real (D : Channel μ ν ρ) (hc : Measurable c) (hl : ∀ z, c z ≤ 1) :
    let f := fun z : X × X ↦ (c z).toReal *
      (∫ s, realDensity ρ z.1 s * realDensity ρ z.2 s ∂ν)
    Integrable f (μ.prod μ) ∧ (∫ z, f z ∂μ.prod μ) = (weighted μ ν ρ c).toReal := by
  have hm : Measurable (pairWeight ν ρ) :=
    Measurable.lintegral_prod_left (f := fun s (z : X × X) ↦ ρ s z.1 * ρ s z.2) D.pair_measurable
  have h := D.bounded hc hl
  rw [D.weighted_eq hc] at h ⊢
  have hr := real_integrals (hm.mul hc) h
  have he : (fun z ↦ (pairWeight ν ρ z * c z).toReal) =ᵐ[μ.prod μ]
      fun z : X × X ↦ (c z).toReal *
        (∫ s, realDensity ρ z.1 s * realDensity ρ z.2 s ∂ν) := by
    filter_upwards [D.edges] with z hz
    rw [hz.2, ENNReal.toReal_mul, mul_comm]
  exact ⟨hr.1.congr he,(integral_congr_ae he.symm).trans hr.2⟩

end FlagRecovery.Polygon
end

/-! ### ChannelEstimate -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {μ : Measure X} {ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {ρ : S → X → ℝ≥0∞} {c : X × X → ℝ≥0∞}

lemma Channel.pair_fee (D : Channel μ ν ρ) (hc : Measurable c) (hl : ∀ z, c z ≤ 1)
    (P : Plane) (N : ℕ) :
    let f := fee P N ν (realDensity ρ) (fun z ↦ (c z).toReal)
    Integrable f (μ.prod μ) ∧ (∫ z, f z ∂μ.prod μ) =
      P.B * (∫⁻ z, c z ∂μ.prod μ).toReal + P.L N *
        (weighted μ ν ρ (fun z ↦ 1 - c z)).toReal := by
  obtain ⟨hf,hf'⟩ := real_integrals hc (finite_average (μ := μ.prod μ) hl)
  have he := D.pair_real ((measurable_const (a := (1 : ℝ≥0∞))).sub hc) (fun _ ↦ tsub_le_self)
  have hu (z) : (1 - c z).toReal = 1 - (c z).toReal := by
    rw [ENNReal.toReal_sub_of_le (hl z) ENNReal.one_ne_top, ENNReal.toReal_one]
  dsimp only at he
  obtain ⟨hg,hg'⟩ := he
  simp only [hu] at hg
  dsimp only [fee, pairFee]
  refine ⟨(hf.const_mul P.B).add (hg.const_mul (P.L N)), ?_⟩
  rw [integral_add (hf.const_mul P.B) (hg.const_mul (P.L N)),
    integral_const_mul, integral_const_mul, hf', ← hg']
  simp only [hu]

def bound (P : Plane) (N : ℕ) (I q e : ℝ≥0∞) :=
  I + (ENNReal.ofReal P.B * q + ENNReal.ofReal (P.L N) * e) +
    ENNReal.ofReal ((P.B+2)/N)

theorem Channel.boundary (D : Channel μ ν ρ) (hc : Measurable c) (hl : ∀ z, c z ≤ 1)
    (P : Plane) (N : ℕ) (hn : 0 < N) :
    ENNReal.ofReal P.A ≤ bound P N (densityCost μ ν ρ) (PairCost.cross μ μ c)
      (weighted μ ν ρ (fun z ↦ 1 - c z)) := by
  by_cases hi : densityCost μ ν ρ = ∞
  · simp [hi,bound]
  have he (z) : (c z).toReal ∈ Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono ENNReal.one_ne_top (hl z)).trans
      ENNReal.toReal_one.le⟩
  have h := (D.rows hi).estimate P hn he (D.pair_fee hc hl P N).1
  rw [(D.pair_fee hc hl P N).2,(D.loss_identity hi).2.1] at h
  have hf := D.bounded ((measurable_const (a := (1 : ℝ≥0∞))).sub hc) (fun _ ↦ tsub_le_self)
  have hb : 0 ≤ P.B := P.nonneg
  have := P.slope_nonneg (N : ℝ)
  simpa (disch := positivity) only [bound, PairCost.cross, ENNReal.ofReal_add,
    ENNReal.ofReal_mul, ENNReal.ofReal_toReal hi, ENNReal.ofReal_toReal hf,
    ENNReal.ofReal_toReal (finite_average (μ := μ.prod μ) hl)] using ENNReal.ofReal_le_ofReal h

end FlagRecovery.Polygon
end

/-! ### ChannelMixture -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {μ : Measure X} {ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {ρ : S → X → ℝ≥0∞} {R : S → Measure X} [∀ s, IsProbabilityMeasure (R s)]

/-- Jointly measurable versions of the conditional densities.
Barycentres and absolute continuity are almost sure statements. -/
structure Mixture (μ : Measure X) (ν : Measure S) (R : S → Measure X)
    (ρ : S → X → ℝ≥0∞) : Prop where
  measurable : Measurable (Function.uncurry ρ)
  marginal : ∀ E : Set X, MeasurableSet E → μ E = ∫⁻ s, R s E ∂ν
  ac : ∀ᵐ s ∂ν, R s ≪ μ
  density : ∀ s, ρ s =ᵐ[μ] (R s).rnDeriv μ

lemma Mixture.channel (Q : Mixture μ ν R ρ) : Channel μ ν ρ := by
  refine ⟨Q.measurable,?_,?_⟩
  · filter_upwards [Q.ac] with s hs
    rw [lintegral_congr_ae (Q.density s),Measure.lintegral_rnDeriv hs,measure_univ]
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    Q.measurable.lintegral_prod_left measurable_const ?_
  intro E hE _
  rw [lintegral_lintegral_swap (f := fun x s ↦ ρ s x) (μ := μ.restrict E)
    (ν := ν) (Q.measurable.comp measurable_swap).aemeasurable,
    setLIntegral_const, one_mul, Q.marginal E hE]
  apply lintegral_congr_ae
  filter_upwards [Q.ac] with s hs
  rw [lintegral_congr_ae (ae_restrict_of_ae (Q.density s)),
    Measure.setLIntegral_rnDeriv hs E]

omit [IsProbabilityMeasure ν] in
lemma Mixture.row_kl (Q : Mixture μ ν R ρ) :
    ∀ᵐ s ∂ν, klDiv (R s) μ = ∫⁻ x, PairCost.loss (ρ s x) ∂μ := by
  filter_upwards [Q.ac] with s hs
  rw [klDiv_eq_lintegral_klFun_of_ac hs]
  apply lintegral_congr_ae
  filter_upwards [Q.density s] with x hx
  rw [hx]
  rfl

omit [IsProbabilityMeasure ν] in
lemma Mixture.reweight (Q : Mixture μ ν R ρ) {c : X × X → ℝ≥0∞}
    (hc : Measurable c) :
    weighted μ ν ρ c = ∫⁻ s, PairCost.cross (R s) (R s) c ∂ν := by
  apply lintegral_congr_ae
  filter_upwards [Q.ac] with s hs
  rw [← PairCost.tilt_both hs hc]
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Q.density s),
    Measure.quasiMeasurePreserving_snd.ae (Q.density s)] with z h₁ h₂
  rw [h₁,h₂]

end FlagRecovery.Polygon
end

/-! ### ChannelAverage -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {μ : Measure X} {ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {ρ : S → X → ℝ≥0∞} {R : S → Measure X} [∀ s, IsProbabilityMeasure (R s)]


lemma average_bound (P : Plane) (N : ℕ) {I q e : X → ℝ≥0∞}
    (hq : Measurable q) (he : Measurable e)
    (h : ∀ᵐ x ∂μ, ENNReal.ofReal P.A ≤ bound P N (I x) (q x) (e x)) :
    ENNReal.ofReal P.A ≤ bound P N (∫⁻ x, I x ∂μ) (∫⁻ x, q x ∂μ) (∫⁻ x, e x ∂μ) := by
  have h₁ := (measurable_const (a := ENNReal.ofReal P.B)).mul hq
  have h₂ := (measurable_const (a := ENNReal.ofReal (P.L N))).mul he
  have hh := lintegral_mono_ae h
  unfold bound at *
  rw [lintegral_const, lintegral_add_right _ measurable_const, lintegral_const,
    lintegral_add_right _ (h₁.add h₂), lintegral_add_left h₁,
    lintegral_const_mul _ hq, lintegral_const_mul _ he] at hh
  simpa using hh

variable {c : X × X → ℝ≥0∞}

lemma Mixture.estimate (Q : Mixture μ ν R ρ) (hc : Measurable c) (hl : ∀ z, c z ≤ 1)
    (P : Plane) (N : ℕ) (hn : 0 < N) :
    ENNReal.ofReal P.A ≤ bound P N (densityCost μ ν ρ) (PairCost.cross μ μ c)
      (∫⁻ s, PairCost.cross (R s) (R s) (fun z ↦ 1 - c z) ∂ν) := by
  rw [← Q.reweight ((measurable_const (a := (1 : ℝ≥0∞))).sub hc)]
  exact Q.channel.boundary hc hl P N hn

end FlagRecovery.Polygon
end

/-! ### ChannelTower -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

variable {Y S X : Type*} [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] {μ : Measure Y} [IsProbabilityMeasure μ]
    {K : Kernel Y S} {P : Kernel (Y × S) X} {Q : Kernel Y X}
    [IsMarkovKernel K] [IsMarkovKernel P] [IsMarkovKernel Q]

lemma tower_law (h : (μ ⊗ₘ K ⊗ₘ P).map (fun z ↦ (z.1.1,z.2)) = μ ⊗ₘ Q) :
    ∀ᵐ y ∂μ, ∀ E : Set X, MeasurableSet E → Q y E = ∫⁻ s, P (y,s) E ∂K y := by
  let R := K ⊗ₖ P
  have he : μ ⊗ₘ Q = μ ⊗ₘ R.snd := by
    rw [← h,← Measure.compProd_assoc,Measure.map_map (by fun_prop)
      (MeasurableEquiv.prodAssoc.symm.measurable)]
    ext E hE
    have hs : Measurable (fun z : Y × (S × X) ↦ (z.1,z.2.2)) := by fun_prop
    change ((μ ⊗ₘ R).map (fun z ↦ (z.1,z.2.2))) E = _
    rw [Measure.map_apply hs hE, Measure.compProd_apply (hs hE),Measure.compProd_apply hE]
    apply lintegral_congr
    intro y
    exact (Kernel.snd_apply' R y (measurable_prodMk_left hE)).symm
  have eq : Q =ᵐ[μ] R.snd := by
    have hq := condKernel_compProd μ Q
    simp only [he] at hq
    exact hq.symm.trans (condKernel_compProd μ R.snd)
  filter_upwards [eq] with y hy E hE
  rw [hy,Kernel.snd_apply' _ _ hE, Kernel.compProd_apply (measurable_snd hE)]
  rfl

abbrev coarse (Q : Kernel Y X) (S : Type*) [MeasurableSpace S] : Kernel (Y × S) X :=
  Q.comap Prod.fst measurable_fst

def sliceInfo (P : Kernel (Y × S) X) (Q : Kernel Y X) (z : Y × S) :=
  ∫⁻ x, PairCost.loss (P.rnDeriv (coarse Q S) z x) ∂Q z.1

omit [Nonempty X] [IsMarkovKernel P] [IsMarkovKernel Q] in
lemma measurable_sliceInfo (P : Kernel (Y × S) X) (Q : Kernel Y X) [IsMarkovKernel Q] :
    Measurable (sliceInfo P Q) :=
  (PairCost.measurable_loss.comp (P.measurable_rnDeriv (coarse Q S))).lintegral_kernel_prod_right'
    (κ := coarse Q S)

lemma tower_channel (h : (μ ⊗ₘ K ⊗ₘ P).map (fun z ↦ (z.1.1,z.2)) = μ ⊗ₘ Q)
    (ha : (μ ⊗ₘ K ⊗ₘ P) ≪ (μ ⊗ₘ K ⊗ₘ coarse Q S)) :
    ∀ᵐ y ∂μ, Mixture (Q y) (K y) (fun s ↦ P (y,s))
      (fun s x ↦ P.rnDeriv (coarse Q S) (y,s) x) := by
  filter_upwards [tower_law h, Measure.ae_ae_of_ae_compProd ha.kernel_of_compProd]
    with y hy ha'
  refine ⟨?_,hy,ha',?_⟩
  · exact (P.measurable_rnDeriv (coarse Q S)).comp
      (show Measurable (fun p : S × X ↦ ((y,p.1),p.2)) by fun_prop)
  · intro s
    exact Kernel.rnDeriv_eq_rnDeriv_measure (κ := P) (η := coarse Q S) (a := (y,s))

end FlagRecovery.Polygon
end
