import Shorten.Transfer

/-! # Large sets of admissible endpoints almost surely -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalUpper
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past
open Likelihood Mesh

section Return

variable {δ : ℝ}

def Frequent (P : ℕ → Prop) :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ M : ℕ → ℕ, (∀ n, M n ≤ n) ∧ Tendsto M atTop atTop ∧
    ∀ᶠ n in atTop, (1-δ)*n ≤ (M n:ℝ) ∧ P (M n)

theorem Frequent.imply {P Q : ℕ → Prop} (h : Frequent P)
    (he : ∀ᶠ m in atTop, P m → Q m) : Frequent Q := by
  intro δ hd hδ
  obtain ⟨M,hM,ht,hh⟩ := h δ hd hδ
  refine ⟨M,hM,ht,?_⟩
  filter_upwards [hh,ht.eventually he] with n hn hn'
  exact ⟨hn.1,hn' hn.2⟩

open Shorten
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} {U : ℕ → Set Ω}

theorem visits (ht : Ergodic T μ) (hg : Large μ U) (hu : Monotone U) :
    ∀ᵐ x ∂μ, Frequent (fun m ↦ T^[m] x ∈ U m) := by
  have hav := ae_all_iff.mpr fun j ↦ average_event ht (hg.measurable j).compl
  have ha := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hg.tendsto
  rw [ENNReal.toReal_zero] at ha
  filter_upwards [hav] with x hx
  intro δ hd hδ
  let u (j m : ℕ) := costOf (U j)ᶜ (T^[m] x)
  have hm : ∀ j k m, j ≤ k → u k m ≤ u j m := by
    intro j k m hjk
    by_cases h : T^[m] x ∈ U j
    · simp [u,costOf,h,hu hjk h]
    have he : u j m = 1 := by simp [u,costOf,h]
    rw [he]
    exact (Shorten.one _).2
  obtain ⟨M,hM,hm,hc,h⟩ := Shorten.diagonal (u := u) (a := fun j ↦ μ.real (U j)ᶜ)
    (fun _ _ ↦ (Shorten.one _).1) hm hx ha hd hδ
  refine ⟨M,hM,hm,?_⟩
  filter_upwards [hc,h.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
  refine ⟨hn,?_⟩
  by_contra h
  simp [u,costOf,h] at hn'

end Return

section Ends

open Shorten
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {v : (ℕ → A) → Y} {R : Ξ × A → Ξ} {x : Ξ} {d : ℕ}
    {f : Ξ × Y → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {t g α δ η : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {B : Form d (Ξ × A)}

set_option maxHeartbeats 1000000 in
theorem models (hR : Measurable R) (ht : Ergodic (walk R) (ν.prod (iid p)))
    (hf : Measurable f) (hv : Measurable v) (hX : BorelFrame X)
    (he : ∀ᵐ z ∂ν.prod (iid p), StepAt B R X (point f v) z)
    (hi : ∀ i, Integrable (cost B i) (ν.prod (iid p)))
    (hc : ∀ i, (∫ z, cost B i z ∂ν.prod (iid p)) = -c i)
    (hα : 0 < α) :
    ∀ᵐ a ∂ν, ∃ (D : ∀ n, Form d (Fin n → A)) (G : ℕ → Set (ℕ → A)),
      (∀ n, MeasurableSet (G n)) ∧ (∀ᵐ w ∂iid p, Frequent fun n ↦ w ∈ G n) ∧
      ∀ n w, w ∈ G n → Triangles.Fits (D n) f v R X c α (a,w) := by
  have hz : Measurable (point f v) := hf.comp (measurable_fst.prodMk (hv.comp measurable_snd))
  obtain ⟨F,hF,hstep⟩ := full_set (actual_ae ht he)
  have hfull : ∀ᵐ z ∂ν.prod (iid p), z ∈ F :=
    ae_iff.mpr (tendsto_nhds_unique (tendsto_const_nhds (x := (ν.prod (iid p)) Fᶜ)) hF.tendsto)
  let T := walk R
  let Z := point f v
  let E := fun n ↦ front F X Z T B c α n ∩ (T^[n] ⁻¹' retained X Z α n)
  have hm (n : ℕ) : MeasurableSet (E n) :=
    (((hF.measurable n).inter (retained_m hX hz α n)).inter
      (band_m ht.measurable (cost_m B) c α n)).inter
      ((ht.measurable.iterate n) (retained_m hX hz α n))
  have hall : ∀ᵐ z ∂ν.prod (iid p), Frequent (fun n ↦ z ∈ E n) := by
    filter_upwards [hfull,band_ae ht (cost_m B) hi hc hα,
      visits ht (retained_large hX hz hα) (retained_mono _ _ hα)] with z h hb hv'
    refine hv'.imply ?_
    filter_upwards [hb,retained_soon X Z hα z] with n hn hs
    exact fun hu ↦ ⟨⟨⟨h,hs⟩,hn⟩,hu⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hall] with a ha
  refine ⟨fun n ↦ (Triangles.product B hR n).pull
    ((measurable_const (a := a)).prodMk measurable_id),
    fun n ↦ Prod.mk a ⁻¹' E n,
    fun n ↦ (measurable_const.prodMk measurable_id) (hm n),ha,?_⟩
  rintro n w ⟨⟨⟨hz',hu⟩,hb'⟩,hs⟩
  have h₀ := hstep (a,w) hz'
  have hx := all_words hR h₀ n
  have ht' : fresh R n (a,w) = (walk R)^[n] (a,w) := (Fibres.along R _ _).symm
  unfold Triangles.Fits
  rw [ht']
  exact ⟨(h₀ 0).first,hx.link,hx.point,in_band hb' hx.link.nz hx.diagonal,
    hu.1,hu.2.1,hs.1,hs.2.1,hs.2.2⟩

end Ends

end LocalUpper
end
