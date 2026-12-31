import Shorten.Terminal

/-! # Retaining initial and terminal charts on each section -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Shorten
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Likelihood Fibres Mesh

section Bands

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} {U : ℕ → Set Ω}
variable {d : ℕ} {α : ℝ} {f : Fin d → Ω → ℝ} {c : Block d} {X : Ω → Frame d} {Z : Ω → Block d}

theorem band_ae (hT : Ergodic T μ) (hf : ∀ i, Measurable (f i))
    (hi : ∀ i, Integrable (f i) μ) (hc : ∀ i, (∫ x, f i x ∂μ) = -c i)
    (hα : 0 < α) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ band T f c α n := by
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
lemma retained_soon (X : Ω → Frame d) (Z : Ω → Block d) (hα : 0 < α) (x : Ω) :
    ∀ᶠ n in atTop, x ∈ retained X Z α n := by
  have h (b : ℝ) := (scale_limit hα).eventually (eventually_ge_atTop b)
  simp only [retained,mem_setOf_eq,Bound,eventually_and,eventually_all]
  exact ⟨fun i j ↦ h _,fun i j ↦ h _,fun i ↦ h _⟩

omit [MeasurableSpace Ω] in
lemma retained_mono (X : Ω → Frame d) (Z : Ω → Block d) (hα : 0 < α) :
    Monotone (retained X Z α) := by
  intro i j hij x hx
  have h : scale α i ≤ scale α j := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hα.le)
  exact ⟨fun a b ↦ (hx.1 a b).trans h,fun a b ↦ (hx.2.1 a b).trans h,
    fun a ↦ (hx.2.2 a).trans h⟩

end Bands

section Front

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {v : (ℕ → A) → Y} {R : Ξ × A → Ξ} {x : Ξ} {d k l : ℕ}
    {f : Ξ × Y → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {q : Rates k} {t g α δ : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {B : Form d (Ξ × A)}

def front (F : Set (Ξ × (ℕ → A))) (X : Ξ × (ℕ → A) → Frame d)
    (Z : Ξ × (ℕ → A) → Block d) (T : Ξ × (ℕ → A) → Ξ × (ℕ → A))
    (B : Form d (Ξ × A)) (c : Block d) (α : ℝ) (n : ℕ) :=
  (F ∩ retained X Z α n) ∩ band T (cost B) c α n

theorem initial (ht : Ergodic (walk R) (ν.prod (iid p))) (hf : Measurable f) (hv : Measurable v)
    (hX : BorelFrame X) (he : ∀ᵐ z ∂ν.prod (iid p), StepAt B R X (point f v) z)
    (hi : ∀ i, Integrable (cost B i) (ν.prod (iid p)))
    (hc : ∀ i, (∫ z, cost B i z ∂ν.prod (iid p)) = -c i)
    (hα : 0 < α) :
    ∃ F : Set (Ξ × (ℕ → A)),
      (∀ x ∈ F, ∀ n : ℕ, StepAt B R X (point f v) ((walk R)^[n] x)) ∧
      ∀ᵐ a ∂ν, Large (iid p) (fun n ↦ Prod.mk a ⁻¹'
        front F X (point f v) (walk R) B c α n) := by
  obtain ⟨F,hF,hstep⟩ := full_set (actual_ae ht he)
  have hz : Measurable (point f v) := hf.comp (measurable_fst.prodMk (hv.comp measurable_snd))
  have hm (n : ℕ) := ((hF.measurable n).inter (retained_m hX hz α n)).inter
    (band_m ht.measurable (cost_m B) c α n)
  have hfull : ∀ᵐ z ∂ν.prod (iid p), z ∈ F :=
    ae_iff.mpr (tendsto_nhds_unique (tendsto_const_nhds (x := (ν.prod (iid p)) Fᶜ)) hF.tendsto)
  have H : ∀ᵐ z ∂ν.prod (iid p), ∀ᶠ n in atTop, z ∈ front F X (point f v) (walk R) B c α n := by
    filter_upwards [hfull,band_ae ht (cost_m B) hi hc hα] with z hv' hb
    filter_upwards [retained_soon X (point f v) hα z,hb] with n h₁ h₂
    exact ⟨⟨hv',h₁⟩,h₂⟩
  refine ⟨F,hstep,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod H] with a ha
  have hma : Measurable (Prod.mk a : (ℕ → A) → Ξ × (ℕ → A)) :=
    measurable_const.prodMk measurable_id
  exact ⟨fun n ↦ hma (hm n), Likelihood.discard (fun n ↦ hma (hm n)) ha⟩

end Front

section Earlier

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {v : (ℕ → A) → Y} {R : Ξ × A → Ξ} {x : Ξ} {d k l : ℕ}
    {f : Ξ × Y → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {q : Rates k} {t g α δ : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {B : Form d (Ξ × A)}

def Earlier (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (f : Ξ × Y → Block d) (R : Ξ × A → Ξ) (X : Ξ × (ℕ → A) → Frame d)
    (c : Block d) (α : ℝ) (a : Ξ) :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ M : ℕ → ℕ, (∀ n, M n ≤ n) ∧ Tendsto M atTop atTop ∧
      (∀ᶠ n in atTop, (1-δ)*n ≤ (M n:ℝ)) ∧
      ∃ (D : ∀ n, Form d (Fin (M n) → A)) (G : ℕ → Set (ℕ → A)),
        Large (iid p) G ∧ ∀ n w, w ∈ G n → Fits (D n) f v R X c α (a,w)

theorem earlier (hR : Measurable R) (ht : Ergodic (walk R) (ν.prod (iid p))) (hf : Measurable f) (hv : Measurable v)
    (hX : BorelFrame X) (he : ∀ᵐ z ∂ν.prod (iid p), StepAt B R X (point f v) z)
    (hi : ∀ i, Integrable (cost B i) (ν.prod (iid p)))
    (hc : ∀ i, (∫ z, cost B i z ∂ν.prod (iid p)) = -c i)
    (hα : 0 < α) :
    ∀ᵐ a ∂ν, Earlier p v f R X c α a := by
  have hz : Measurable (point f v) := hf.comp (measurable_fst.prodMk (hv.comp measurable_snd))
  obtain ⟨F,hall,h₀⟩ := initial ht hf hv hX he hi hc hα
  have h₁ := terminal ht (retained_large hX hz hα) (retained_mono _ _ hα)
  filter_upwards [h₀,h₁] with a ha hb
  intro δ hδ hd
  obtain ⟨M,hM,hm,hw,hg⟩ := hb δ hδ hd
  have hinit : Large (iid p) (fun n ↦ Prod.mk a ⁻¹'
      front F X (point f v) (walk R) B c α (M n)) :=
    ⟨fun n ↦ ha.measurable (M n),ha.tendsto.comp hm⟩
  refine ⟨M,hM,hm,hw,fun n ↦ (product B hR (M n)).pull
    ((measurable_const (a := a)).prodMk measurable_id),_,hinit.inter hg,?_⟩
  rintro n w ⟨⟨⟨hz',hu⟩,hb'⟩,hs⟩
  have hstep := hall (a,w) hz'
  have hx := all_words hR hstep (M n)
  have ht' : fresh R (M n) (a,w) = (walk R)^[M n] (a,w) := (Fibres.along R _ _).symm
  unfold Triangles.Fits
  rw [ht']
  exact ⟨(hstep 0).first,hx.link,hx.point,in_band hb' hx.link.nz hx.diagonal,
    hu.1,hu.2.1,hs.1,hs.2.1,hs.2.2⟩

end Earlier

end Shorten
end
