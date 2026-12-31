import Atlas.Exterior
import Typical.Events

/-! # Uniform transversality for an equivariant reading of iid letters -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Typical

section Saturate

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] {p : Measure A}
    [IsProbabilityMeasure p]
/-- A path event which keeps a fixed chance of failure after every
prefix has probability zero. The prefix may choose the test itself. -/
theorem saturate {S : Set (ℕ → A)} (hS : MeasurableSet S)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ n, ∀ᵐ w ∂iid p, w ∈ S →
      c ≤ (iid p).real {z | Probe.splice n (w,z) ∉ S}) : iid p S = 0 := by
  by_contra hx
  have hpos : 0 < (iid p).real S := by
    apply lt_of_le_of_ne measureReal_nonneg
    exact Ne.symm (mt (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hx)
  let f := S.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hS
  obtain ⟨n,hn⟩ := (resample p hf zero_lt_one (half_pos (mul_pos hc hpos))).exists
  let E := {z | 1 ≤ dist (f (Probe.splice n z)) (f z.1)}
  have he : MeasurableSet E := measurableSet_le measurable_const
    ((hf.comp (Probe.splice_law p n).measurable).dist (hf.comp measurable_fst))
  suffices c*(iid p).real S ≤ ((iid p).prod (iid p)).real E by
    exact (half_lt_self (mul_pos hc hpos)).not_ge (this.trans hn)
  apply Atlas.sections hS he hc.le
  filter_upwards [h n] with w hw
  intro h'
  refine (hw h').trans (measureReal_mono ?_)
  intro z hz
  change 1 ≤ dist (f (Probe.splice n (w,z))) (f w)
  simp [f,indicator_of_notMem (show Probe.splice n (w,z) ∉ S from hz),h',Real.dist_eq]

end Saturate

section NullPlanes

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] {p : Measure A}
    [IsProbabilityMeasure p]
open Matrix
variable {J : Type*} [Fintype J] [DecidableEq J] {z : (ℕ → A) → J → ℝ}
/-- For an equivariant reading of an independent sequence, spanning
already rules out *positive* mass on any single hyperplane.
No strong irreducibility, moment, proximality or quantitative estimate
is assumed here. The prefix matrices need not be chosen measurably. -/
theorem null_planes (hs : Spans (iid p) z)
    (he : ∀ n, ∃ P : (Fin n → A) → Basis J,
      ∀ᵐ w ∂iid p, ∃ t : ℝ, (P (takeWord n w)).val *ᵥ z (tailSeq n w) = t • z w)
    {b : J → ℝ} (hb : b ≠ 0) (hm : MeasurableSet {w | b ⬝ᵥ z w = 0}) :
    iid p {w | b ⬝ᵥ z w = 0} = 0 := by
  obtain ⟨c,hc,hu⟩ := hs.uniform
  apply saturate hm hc
  intro n
  obtain ⟨P,hP⟩ := he n
  filter_upwards [Measure.ae_ae_of_ae_prod
    ((Probe.splice_law p n).quasiMeasurePreserving.ae hP)] with w hw
  intro _
  let M := P (takeWord n w)
  let a := b ᵥ* M.val
  have ha : a ≠ 0 := by
    intro hz
    apply hb
    exact vecMul_injective_of_isUnit M.isUnit (hz.trans (zero_vecMul _).symm)
  have hp := norm_pos_iff.mpr ha
  have h1 : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  refine (hu _ h1).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hw] with y hy
  intro h h'
  change b ⬝ᵥ z (Probe.splice n (w,y)) = 0 at h'
  change c ≤ |(‖a‖⁻¹ • a) ⬝ᵥ z y| at h
  obtain ⟨t,ht⟩ := hy
  rw [keep,Probe.after_splice] at ht
  have hz : a ⬝ᵥ z y = 0 := by
    unfold a M
    rw [← dotProduct_mulVec,ht,dotProduct_smul,h',smul_zero]
  rw [smul_dotProduct,hz,smul_zero,abs_zero] at h
  exact hc.not_ge h

end NullPlanes

section Thin

open MeasureTheory Matrix LocalTest.Masked.Atlas
open scoped ENNReal
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} [IsFiniteMeasure μ] {z : Ω → J → ℝ}
/-- Uniform qualitative transversality. The normalised vector itself
does not have to be measurable if the absolute tests are. -/
theorem thin (hm : ∀ b : J → ℝ, Measurable fun w => |b ⬝ᵥ z w|)
    (hn : ∀ b : J → ℝ, b ≠ 0 → μ {w | b ⬝ᵥ z w = 0} = 0)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : J → ℝ,
      μ.real {w | |b ⬝ᵥ z w| < c * ‖b‖} ≤ σ := by
  suffices ∃ c : ℝ, 0 < c ∧ ∀ b : J → ℝ, ‖b‖ = 1 →
      μ.real {w | |b ⬝ᵥ z w| < c} ≤ σ by
    obtain ⟨c,hc,h⟩ := this
    refine ⟨c,hc,?_⟩
    intro b
    by_cases hz : b = 0
    · simpa [hz] using hσ.le
    have hp := norm_pos_iff.mpr hz
    have hu : ‖‖b‖⁻¹ • b‖ = 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
    refine (measureReal_mono ?_).trans (h _ hu)
    intro w hw
    change |(‖b‖⁻¹ • b) ⬝ᵥ z w| < c
    rw [smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),
      inv_mul_lt_iff₀ hp,mul_comm]
    exact hw
  by_contra! hf
  let r (n : ℕ) := (1/2:ℝ)^n
  have hr (n) : 0 < r n := by unfold r; positivity
  choose b hb hbad using fun n => hf (r n) (hr n)
  have hs (n) : b n ∈ Metric.sphere (0 : J → ℝ) 1 := by
    simpa [Metric.mem_sphere] using hb n
  obtain ⟨a,ha,φ,hφ,ht⟩ := (isCompact_sphere _ _).tendsto_subseq hs
  have h0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  have he : Likely μ (fun n w => r (φ n) ≤ |b (φ n) ⬝ᵥ z w|) := by
    apply Likely.of_ae (fun n => measurableSet_le measurable_const (hm _))
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hn a h0)] with w hw
    have h₁ : Continuous (fun u : J → ℝ => |u ⬝ᵥ z w|) :=
      (continuous_id.dotProduct continuous_const).abs
    have h₂ : Tendsto r atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h₃ : 0 < |a ⬝ᵥ z w| := abs_pos.mpr hw
    obtain ⟨t,ht₁,ht₂⟩ := exists_between h₃
    filter_upwards [(h₂.comp hφ.tendsto_atTop).eventually (gt_mem_nhds ht₁),
      ((h₁.tendsto a).comp ht).eventually (lt_mem_nhds ht₂)] with n h4 h5
    exact (lt_trans h4 h5).le
  obtain ⟨n,U,_,hu,h⟩ := (he σ hσ).exists
  apply (hbad (φ n)).not_ge
  refine (measureReal_mono ?_).trans hu
  exact fun w hw hw' => not_lt.mpr (h w hw') hw

end Thin

section Split

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] {p : Measure A}
    [IsProbabilityMeasure p]
variable {T : Set A} {n : ℕ}
/-- Off a null set, any direction depending on the initial word
may be used in a test on its independent tail. Countability is used
only to choose the tests without a measurable selector. -/
theorem split {σ : ℝ} (hσ : 0 < σ) (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T)
    {B : (Fin n → A) → Set (ℕ → A)} (hm : ∀ u, MeasurableSet (B u))
    (hb : ∀ u, (iid p).real (B u) ≤ σ) :
    ∃ U : Set (ℕ → A), MeasurableSet U ∧ (iid p).real Uᶜ ≤ σ ∧
      ∀ w ∈ U, tailSeq n w ∉ B (takeWord n w) := by
  let U := {w | takeWord n w ∈ words T n ∧ tailSeq n w ∉ B (takeWord n w)}
  have hU : MeasurableSet U := by
    have he : U = ⋃ u ∈ words T n,
        takeWord n ⁻¹' {u} ∩ tailSeq n ⁻¹' (B u)ᶜ := by
      ext w
      constructor
      · intro h
        exact mem_iUnion₂.mpr ⟨_,h.1,rfl,h.2⟩
      intro h
      obtain ⟨u,hu,h₁,h₂⟩ := mem_iUnion₂.mp h
      change takeWord n w = u at h₁
      subst u
      exact ⟨hu,h₂⟩
    rw [he]
    exact MeasurableSet.biUnion (words_countable hT n) fun u _ =>
      ((measurable_takeWord n) (measurableSet_singleton u)).inter
        ((measurable_tailSeq n) (hm u).compl)
  refine ⟨U,hU,?_,fun _ hw => hw.2⟩
  have hsp := Probe.splice_law p n
  rw [← hsp.measureReal_preimage hU.compl.nullMeasurableSet]
  apply ENNReal.toReal_le_of_le_ofReal hσ.le
  rw [Measure.prod_apply (hsp.measurable hU.compl)]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal σ) ?_).trans_eq (by simp)
  filter_upwards [words_ae ht n] with w hw
  refine (measure_mono ?_).trans
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hσ.le).mpr (hb (takeWord n w)))
  intro y hy
  change Probe.splice n (w,y) ∉ U at hy
  by_contra hf
  apply hy
  unfold U
  simp only [mem_setOf,keep,Probe.after_splice]
  exact ⟨hw,hf⟩

end Split

section Oblique

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] {p : Measure A}
    [IsProbabilityMeasure p]
open Matrix
variable {J : Type*} [Fintype J] [DecidableEq J] {z : (ℕ → A) → J → ℝ}
/-- One comparison constant suffices for all lengths and adaptive
word directions. Exceptional sets need not be nested in the length. -/
theorem oblique {T : Set A} (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T)
    (hs : Spans (iid p) z)
    (he : ∀ n, ∃ P : (Fin n → A) → Basis J,
      ∀ᵐ w ∂iid p, ∃ t : ℝ, (P (takeWord n w)).val *ᵥ z (tailSeq n w) = t • z w)
    (hm : ∀ b : J → ℝ, Measurable fun w => |b ⬝ᵥ z w|)
    (b : ∀ n, (Fin n → A) → J → ℝ) :
    Controlled (iid p) (fun c n w => ‖b n (takeWord n w)‖ ≤
      c * |b n (takeWord n w) ⬝ᵥ z (tailSeq n w)|) := by
  have hn (a : J → ℝ) (ha : a ≠ 0) : iid p {w | a ⬝ᵥ z w = 0} = 0 := by
    apply null_planes hs he ha
    simpa only [abs_eq_zero] using measurableSet_eq_fun (hm a) (measurable_const (a := 0))
  intro σ hσ
  obtain ⟨d,hd,h⟩ := thin hm hn hσ
  refine ⟨max 1 d⁻¹,le_max_left _ _,?_⟩
  intro n
  obtain ⟨U,hU,hu,hx⟩ := split hσ hT ht
    (B := fun u => {w | |b n u ⬝ᵥ z w| < d * ‖b n u‖})
    (fun _ => measurableSet_lt (hm _) measurable_const) (fun _ => h _)
  refine ⟨U,hU,hu,?_⟩
  intro w hw c hc
  refine le_trans (b := d⁻¹ * |b n (takeWord n w) ⬝ᵥ z (tailSeq n w)|) ?_
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hc) (abs_nonneg _))
  exact (le_inv_mul_iff₀ hd).mpr (le_of_not_gt (hx w hw))

end Oblique

end LocalTest.Masked.Typical
end
