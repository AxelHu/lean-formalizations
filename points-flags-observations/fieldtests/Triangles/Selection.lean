import Triangles.Along
import Triangles.Plan

/-! # A countable family of tests before disintegration -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Triangles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical

section Cutoffs

variable {d : ℕ} {α : ℝ}

section Cut

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → Block d} {X : Ω → Frame d}

lemma scale_limit (hα : 0 < α) : Tendsto (scale α) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hα)

def retained (X : Ω → Frame d) (Z : Ω → Block d) (α : ℝ) (n : ℕ) : Set Ω :=
  {x | Bound (X x).val (scale α n) ∧ Bound (X x).inv (scale α n) ∧
    ∀ i, |Z x i| ≤ scale α n}

lemma retained_m (hX : BorelFrame X) (hZ : Measurable Z) (α : ℝ) (n : ℕ) :
    MeasurableSet (retained X Z α n) := by
  have hm : Measurable (fun x : ℝ ↦ |x|) := continuous_abs.measurable
  simp only [retained,Bound,setOf_forall,setOf_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_le (hm.comp (hX i j)) measurable_const
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_le (hm.comp (hX.inverse i j)) measurable_const
  · exact MeasurableSet.iInter fun i ↦
      measurableSet_le (hm.comp ((measurable_pi_apply i).comp hZ)) measurable_const

lemma retained_large (hX : BorelFrame X) (hZ : Measurable Z) (hα : 0 < α) :
    Mesh.Large μ (retained X Z α) := by
  have hm := retained_m hX hZ α
  refine ⟨hm,Likelihood.discard hm (ae_of_all _ fun x ↦ ?_)⟩
  have h (b : ℝ) := (scale_limit hα).eventually (eventually_ge_atTop b)
  simp only [retained,mem_setOf_eq,Bound,eventually_and,eventually_all]
  exact ⟨fun i j ↦ h _, fun i j ↦ h _,fun i ↦ h _⟩

omit [IsProbabilityMeasure μ] in
lemma full_set {P : Ω → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∃ F : Set Ω, Mesh.Large μ (fun _ ↦ F) ∧ ∀ x ∈ F, P x := by
  obtain ⟨U,hu,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  exact ⟨Uᶜ, ⟨fun _ ↦ hm.compl, by simp only [compl_compl,hn]; exact tendsto_const_nhds⟩,
    fun x hx ↦ Classical.byContradiction fun h ↦ hx (hu h)⟩

end Cut

end Cutoffs

section ActualRates

open Likelihood

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {α : ℝ} {f : Fin d → Ω → ℝ} {c : Block d} {T : Ω → Ω}

def band (T : Ω → Ω) (f : Fin d → Ω → ℝ) (c : Block d)
    (α : ℝ) (n : ℕ) : Set Ω :=
  {x | ∀ i, (-c i-α)*n ≤ score T (f i) n x ∧ score T (f i) n x ≤ (-c i+α)*n}

lemma band_m (hT : Measurable T) (hf : ∀ i, Measurable (f i)) (c : Block d)
    (α : ℝ) (n : ℕ) : MeasurableSet (band T f c α n) := by
  have hm (i : Fin d) : Measurable (score T (f i) n) :=
    Finset.measurable_fun_sum _ fun j _ ↦ (hf i).comp (hT.iterate j)
  simp only [band,setOf_forall,setOf_and]
  exact MeasurableSet.iInter fun i ↦
    (measurableSet_le measurable_const (hm i)).inter (measurableSet_le (hm i) measurable_const)

theorem long_band (hT : Ergodic T μ) (hf : ∀ i, Measurable (f i))
    (hi : ∀ i, Integrable (f i) μ) (hc : ∀ i, (∫ x, f i x ∂μ) = -c i)
    (hα : 0 < α) : Mesh.Large μ (band T f c α) := by
  have hm := band_m hT.measurable hf c α
  refine ⟨hm,Likelihood.discard hm ?_⟩
  have h (i : Fin d) : ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      (-c i-α)*n ≤ score T (f i) n x ∧ score T (f i) n x ≤ (-c i+α)*n := by
    have hl : -c i-α < ∫ x, f i x ∂μ := by rw [hc]; linarith
    have hu : (∫ x, f i x ∂μ) < -c i+α := by rw [hc]; linarith
    filter_upwards [Likelihood.lower hT (hf i) (hi i) hl, Likelihood.upper hT (hf i) (hi i) hu]
      with x hx hx'
    exact hx.and hx'
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact eventually_all.mpr hx

omit [MeasurableSpace Ω] in
lemma in_band {n : ℕ} {x : Ω} {s : Block d}
    (h : x ∈ band T f c α n)
    (hn : ∀ i, s i ≠ 0) (he : ∀ i, log |s i| = score T (f i) n x) :
    Spectral c s α n where
  lo i := by
    have h' := exp_le_exp.mpr (h i).1
    rwa [← he i,exp_log (abs_pos.mpr (hn i))] at h'
  hi i := by
    have h' := exp_le_exp.mpr (h i).2
    rwa [← he i,exp_log (abs_pos.mpr (hn i))] at h'

end ActualRates

section JointWords

open Fibres

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {v : (ℕ → A) → Y} {R : Ξ × A → Ξ} {x : Ξ} {d k l : ℕ}
    {f : Ξ × Y → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {N : ℕ → ℕ} {q : Rates k} {t g r L : ℝ}

variable
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {B : Form d (Ξ × A)}
    {α : ℝ}

omit [IsProbabilityMeasure p] [MeasurableSpace Y] [IsProbabilityMeasure ν] in
lemma actual_ae (ht : Ergodic (walk R) (ν.prod (iid p)))
    (he : ∀ᵐ z ∂ν.prod (iid p), StepAt B R X (point f v) z) :
    ∀ᵐ z ∂ν.prod (iid p), ∀ i : ℕ, StepAt B R X (point f v) ((walk R)^[i] z) :=
  ae_all_iff.mpr fun i ↦
    (ht.toMeasurePreserving.iterate i).quasiMeasurePreserving.ae he

theorem joint_large (hR : Measurable R)
    (ht : Ergodic (walk R) (ν.prod (iid p))) (hf : Measurable f) (hv : Measurable v)
    (hX : BorelFrame X) (he : ∀ᵐ z ∂ν.prod (iid p), StepAt B R X (point f v) z)
    (hi : ∀ i, Integrable (cost B i) (ν.prod (iid p)))
    (hc : ∀ i, (∫ z, cost B i z ∂ν.prod (iid p)) = -c i)
    (hα : 0 < α) :
    ∃ S : ℕ → Set (Ξ × (ℕ → A)), Mesh.Large (ν.prod (iid p)) S ∧
      ∀ n, ∀ z ∈ S n, Fits ((product B hR n).pull
        ((measurable_const (a := z.1)).prodMk measurable_id)) f v R X c α z := by
  have hz : Measurable (point f v) := hf.comp (measurable_fst.prodMk (hv.comp measurable_snd))
  have h₀ := retained_large (μ := ν.prod (iid p)) hX hz hα
  have h₁ := h₀.pull (fun n ↦ ht.toMeasurePreserving.iterate n)
  have h₂ := long_band ht (cost_m B) hi hc hα
  obtain ⟨F,hF,hstep⟩ := full_set (actual_ae ht he)
  refine ⟨_,((hF.inter h₀).inter h₁).inter h₂,?_⟩
  rintro n z ⟨⟨⟨hz,hu⟩,hs⟩,hb⟩
  have hall := hstep z hz
  have hx := all_words hR hall n
  have ht' : fresh R n z = (walk R)^[n] z := (Fibres.along R n z).symm
  unfold Fits
  rw [ht']
  exact ⟨(hall 0).first,hx.link,hx.point,in_band hb hx.link.nz hx.diagonal,
    hu.1,hu.2.1,hs.1,hs.2.1,hs.2.2⟩

end JointWords

section EveryModel

open Fibres

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {v : (ℕ → A) → Y} {R : Ξ × A → Ξ} {x : Ξ} {d k l : ℕ}
    {f : Ξ × Y → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {N : ℕ → ℕ} {q : Rates k} {t g r L : ℝ}

variable {ν : Measure Ξ} [IsProbabilityMeasure ν] {B : Form d (Ξ × A)}
    {α : ℝ}

/-- The simultaneous choice of a reference in the fibre argument only
needs a countable family of truncations of the two endpoint frames. -/
theorem all_models (hR : Measurable R)
    (ht : Ergodic (walk R) (ν.prod (iid p))) (hf : Measurable f) (hv : Measurable v)
    (hX : BorelFrame X) (he : ∀ᵐ z ∂ν.prod (iid p), StepAt B R X (point f v) z)
    (hi : ∀ i, Integrable (cost B i) (ν.prod (iid p)))
    (hc : ∀ i, (∫ z, cost B i z ∂ν.prod (iid p)) = -c i) :
    ∃ S : ℕ → ℕ → Set (Ξ × (ℕ → A)), (∀ j, Mesh.Large (ν.prod (iid p)) (S j)) ∧
      ∀ (N : ℕ → ℕ) (x : Ξ),
        (∀ j, Mesh.Large (iid p) (fun i ↦ Prod.mk x ⁻¹' S j (N i))) →
        Models p v f R X c x N := by
  have hp (j : ℕ) : (0:ℝ) < 1 / (j+1:ℝ) := by positivity
  choose S hS h using fun j ↦ joint_large hR ht hf hv hX he hi hc (hp j)
  refine ⟨S,hS,?_⟩
  intro N x hx a ha
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt ha
  refine ⟨_,hp j,hj,fun n ↦ (product B hR (N n)).pull
    ((measurable_const (a := x)).prodMk measurable_id),_,hx j,?_⟩
  exact Eventually.of_forall fun i w hw ↦ h j (N i) (x,w) hw

end EveryModel

end Triangles
end
