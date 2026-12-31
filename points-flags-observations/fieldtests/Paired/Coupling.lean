import Paired.SmallBall

/-! # A fresh stationary state supplies a forward test -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Augment

variable {W : Type u} {X J : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace J]
    {p : Measure W} {μ : Measure X}
    {c d L a C : ℝ} {R : J × X → ℝ} {Y : X → ℝ}

/-- The comparison point is another stationary input moved by the original
block. There is no requirement that the step itself be a strict contraction. -/
structure Coupled (p : Measure W) (μ : Measure X) (R : J × X → ℝ) (Y : X → ℝ)
    (a C c d L : ℝ) where
  step : W × X → X
  law : MeasurePreserving step (p.prod μ) μ
  input : ∀ x, Integrable (fun w ↦ Y (step (w,x))) p
  drift : ∀ x, (∫ w, Y (step (w,x)) ∂p) ≤ C + a*Y x
  update : J × W → J
  upd : Measurable update
  cost : W → ℝ
  meas : Measurable cost
  one : ∀ w, 1 ≤ cost w
  moment : ∃ s : ℝ, 0 < s ∧ Integrable (fun w ↦ cost w ^ s) p
  pull : ∀ j w x, R (update (j,w),x) ≤ cost w * R (j,step (w,x))
  err : X → Set (W × X)
  event : ∀ x, MeasurableSet (err x)
  rare : ∀ x, Y x ≤ L → (p.prod μ).real (err x) ≤ c/8
  close : ∀ x z, z ∉ err x → ∀ j, R (j,step z) ≤ R (j,step (z.1,x)) + d

variable [IsProbabilityMeasure p] [IsProbabilityMeasure μ]

namespace Coupled
variable (h : Coupled p μ R Y a C c d L)

def reading (hm : Measurable R) (hp : ∀ j, c ≤ μ.real {x | 2*d ≤ R (j,x)}) :
    Reading (p.prod μ) J c where
  update jz := h.update (jz.1,jz.2.1)
  meas := h.upd.comp (measurable_fst.prodMk measurable_snd.fst)
  good := {jz | 2*d ≤ R (jz.1,h.step jz.2)}
  event := measurableSet_le measurable_const
    (hm.comp (measurable_fst.prodMk (h.law.measurable.comp measurable_snd)))
  prob j := by
    have he : MeasurableSet {x | 2*d ≤ R (j,x)} := measurableSet_le measurable_const
      (hm.comp (measurable_const.prodMk measurable_id))
    exact (hp j).trans_eq (h.law.measureReal_preimage he.nullMeasurableSet).symm

def block (hm : Measurable R) (hd : 0 < d)
    (hp : ∀ j, c ≤ μ.real {x | 2*d ≤ R (j,x)}) :
    Block (p.prod μ) μ R Y a C c L where
  step u := h.step (u.1.1,u.2)
  law := h.law.comp (measurePreserving_fst.prod (MeasurePreserving.id μ))
  input x := measurePreserving_fst.integrable_comp_of_integrable (h.input x)
  drift x := by
    have hi := measurePreserving_fst (μ := p) (ν := μ) |>.integrable_comp_of_integrable (h.input x)
    have he := integral_prod _ hi
    simpa [Function.comp_def] using (he.trans_le (by simpa [Function.comp_def] using h.drift x))
  read := h.reading hm hp
  cost := h.cost ∘ Prod.fst
  meas := h.meas.comp measurable_fst
  one z := h.one z.1
  moment := by
    obtain ⟨s,hs,hi⟩ := h.moment
    exact ⟨s,hs,measurePreserving_fst.integrable_comp_of_integrable hi⟩
  pull j z x := h.pull j z.1 x
  err := h.err
  event := h.event
  rare := h.rare
  d := d
  pos := hd
  hit j z x hz he := by
    change 2*d ≤ R (j,h.step z) at hz
    change d ≤ R (j,h.step (z.1,x))
    linarith [h.close x z he j]

end Coupled

end Augment

section EscapeMass

variable {X J : Type*} [MeasurableSpace X] [MeasurableSpace J]
    [TopologicalSpace J] [CompactSpace J] [FirstCountableTopology J] [Nonempty J]
    {μ : Measure X} [IsProbabilityMeasure μ] {R : J × X → ℝ}

/-- Clipping removes any moment requirement on the observation itself. -/
theorem positive_test (hm : Measurable R) (hn : ∀ j x, 0 ≤ R (j,x))
    (hc : ∀ x, Continuous (fun j ↦ R (j,x)))
    (hs : ∀ j, ¬∀ᵐ x ∂μ, R (j,x) = 0) :
    ∃ c d : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < d ∧ ∀ j, c ≤ μ.real {x | 2*d ≤ R (j,x)} := by
  let f := fun j x ↦ min (1:ℝ) (R (j,x))
  have hp (j : J) (x : X) : 0 ≤ f j x := le_min zero_le_one (hn j x)
  have hb (j : J) : ∀ᵐ x ∂μ, ‖f j x‖ ≤ 1 := ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (hp j x)]
    exact min_le_left ..
  have he (j : J) : Measurable (fun x ↦ R (j,x)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hF (j : J) : AEStronglyMeasurable (f j) μ :=
    (measurable_const.min (he j)).aestronglyMeasurable
  have hi (j : J) : Integrable (f j) μ := (integrable_const (1:ℝ)).mono' (hF j) (hb j)
  have hct := continuous_of_dominated (F := f) (bound := fun _ ↦ (1:ℝ))
    hF hb (integrable_const _) (ae_of_all _ fun x ↦ continuous_const.min (hc x))
  obtain ⟨j₀,_,hl⟩ := isCompact_univ.exists_isMinOn univ_nonempty hct.continuousOn
  let m := ∫ x, f j₀ x ∂μ
  have hpos : 0 < m := by
    apply lt_of_le_of_ne (integral_nonneg (hp j₀))
    intro h
    apply hs j₀
    filter_upwards [(integral_eq_zero_iff_of_nonneg (hp j₀) (hi j₀)).mp h.symm] with x hx
    by_contra hne
    have hlt : 0 < f j₀ x := lt_min zero_lt_one (lt_of_le_of_ne (hn _ _) (Ne.symm hne))
    exact hlt.ne' hx
  have hu : m ≤ 1 := by
    simpa only [integral_const,probReal_univ,one_smul] using integral_mono (hi j₀)
      (integrable_const (1:ℝ)) (fun x ↦ show f j₀ x ≤ 1 from min_le_left ..)
  refine ⟨m/2,m/4,half_pos hpos,by linarith,by positivity,fun j ↦ ?_⟩
  let d := m/4
  let E := {x | 2*d ≤ R (j,x)}
  have hE : MeasurableSet E := measurableSet_le measurable_const (he j)
  have h₁ : Integrable (E.indicator (fun _ ↦ (1:ℝ))) μ := (integrable_const _).indicator hE
  have h₂ : Integrable (fun _ : X ↦ 2*d) μ := integrable_const _
  have hbound : m ≤ 2*d + μ.real E := by
    refine (hl (mem_univ j)).trans ?_
    have hf : f j ≤ (fun _ ↦ 2*d) + E.indicator (fun _ ↦ (1:ℝ)) := by
      intro x
      rw [Pi.add_apply]
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]
        exact (min_le_left ..).trans (le_add_of_nonneg_left (by unfold d; positivity))
      · rw [Set.indicator_of_notMem hx,add_zero]
        exact (min_le_right ..).trans (le_of_not_ge hx)
    have hx := integral_mono (hi j) (h₂.add h₁) hf
    rwa [integral_add' h₂ h₁,integral_const,probReal_univ,one_smul,
      integral_indicator_const _ hE,smul_eq_mul,mul_one] at hx
  change m/2 ≤ μ.real E
  unfold d at hbound
  linarith

end EscapeMass

section Tests

variable {X J : Type*} [MeasurableSpace X] [MeasurableSpace J]
    {μ : Measure X}
    {c d a C : ℝ} {R : J × X → ℝ} {Y : X → ℝ}

    [IsProbabilityMeasure μ] {ι : Type*} {W : ι → Type u}
    [∀ i, MeasurableSpace (W i)] {p : ∀ i, Measure (W i)} [∀ i, IsProbabilityMeasure (p i)]

theorem power_of_blocks (hm : Measurable R) (s : Drift μ Y)
    (ha : a < 1) (hC : 0 ≤ C) (hc : 0 < c) (hc' : c ≤ 1)
    (blocks : ∀ L, 0 ≤ L → ∃ i, Nonempty (Block (p i) μ R Y a C c L)) :
    Power μ R := by
  obtain ⟨k,e,L,h⟩ := tune ha hC hc hc'
  obtain ⟨i,⟨b⟩⟩ := blocks L h.place
  exact b.power s h hC hm

variable [TopologicalSpace J] [CompactSpace J] [FirstCountableTopology J] [Nonempty J]

/-- Only one finite accuracy is used. Neither a convergence rate nor a
quantitative spanning constant is required as an input. -/
theorem power_of_coupling (hm : Measurable R) (hn : ∀ j x, 0 ≤ R (j,x))
    (hct : ∀ x, Continuous (fun j ↦ R (j,x))) (hs : ∀ j, ¬∀ᵐ x ∂μ, R (j,x) = 0)
    (s : Drift μ Y) (ha : a < 1) (hC : 0 ≤ C)
    (blocks : ∀ c d L, 0 < c → c ≤ 1 → 0 < d → 0 ≤ L →
      ∃ i, Nonempty (Coupled (p i) μ R Y a C c d L)) :
    Power μ R := by
  obtain ⟨b,δ,hb,hb',hd,h⟩ := positive_test hm hn hct hs
  apply power_of_blocks (p := fun i ↦ (p i).prod μ) hm s ha hC hb hb'
  intro L hL
  obtain ⟨i,⟨g⟩⟩ := blocks b δ L hb hb' hd hL
  exact ⟨i,⟨g.block hm hd h⟩⟩

end Tests

end Paired
end
