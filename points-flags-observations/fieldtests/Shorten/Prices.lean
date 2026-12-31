import Shorten.Earlier
import Shorten.Columns

/-! # Conditional word covers and the two cell prices -/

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

section Patches

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {v : (ℕ → A) → Y} {R : Ξ × A → Ξ} {x : Ξ} {d k l : ℕ}
    {f : Ξ × Y → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {q : Rates k} {t g α δ : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {B : Form d (Ξ × A)}
variable [MeasurableSingletonClass Ξ]

omit [MeasurableSpace Y] in
theorem patch_at (hg : 0 < g) (hgaps : Gaps c g)
    (h : ∀ j : ℕ, Earlier p v f R X c (1 / (j+1:ℝ)) x) (t : ℝ) :
    Patches (Measure.dirac x) (iid p) v f takeWord c t := by
  intro δ hδ
  obtain ⟨β,hβ,h₁,hr⟩ := room c hδ
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0 < min (δ/8) (g/3) by positivity)
  let α : ℝ := 1 / (j+1:ℝ)
  have hα : 0 < α := by unfold α; positivity
  have hs : 4*α ≤ δ/2 := by linarith only [(lt_min_iff.mp hj).1]
  have ht : 3*α < g := by linarith only [(lt_min_iff.mp hj).2]
  obtain ⟨M,hm,hM,hb,D,G,hG,hg'⟩ := h j β hβ h₁
  refine ⟨fun n ↦ Prod.snd ⁻¹' G n,?_,?_⟩
  · exact (hG.pull (T := fun _ ↦ Prod.snd) fun _ ↦ measurePreserving_snd).tendsto
  have ha := Triangles.absorb 2 zero_lt_one (show 3*α < 4*α by linarith only [hα])
  filter_upwards [hb,hM.eventually (diam_bound d ht),hM.eventually ha] with n hn hx ha'
  refine ⟨measurable_snd (hG.measurable n),?_⟩
  rw [ae_dirac_eq,Filter.eventually_pure]
  rw [one_mul] at ha'
  exact enclose (D n) hgaps (hm n) hx (compare hα hs hr (hm n) hn ha') (hg' n) t

theorem covers (hR : Measurable R) (ht : Ergodic (walk R) (ν.prod (iid p))) (hf : Measurable f) (hv : Measurable v)
    (hX : BorelFrame X) (he : ∀ᵐ z ∂ν.prod (iid p), StepAt B R X (point f v) z)
    (hi : ∀ i, Integrable (cost B i) (ν.prod (iid p)))
    (hc : ∀ i, (∫ z, cost B i z ∂ν.prod (iid p)) = -c i)
    (hg : 0 < g) (hgaps : Gaps c g) :
    ∀ᵐ a ∂ν, ∀ t : ℝ, Patches (Measure.dirac a) (iid p) v f takeWord c t := by
  have h (j : ℕ) := earlier hR ht hf hv hX he hi hc
    (show 0 < 1 / (j+1:ℝ) by positivity)
  exact (ae_all_iff.mpr h).mono fun _ hx ↦ patch_at hg hgaps hx

end Patches

section Prices

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {d k : ℕ} {q : Rates k} {f : Ξ × Y → Block d} {x : Ξ}
    {c : Block d} {D t : ℝ}

theorem cell_prices (h : Patches (Measure.dirac x) (iid p) v f takeWord c t)
    (hf : Measurable f) (hv : Measurable v)
    (hl : ∀ᵐ w ∂iid p, Mesh.Lower (iid p) (fun w ↦ f (x,v w)) D w) (ht : 0 < t) :
    Prices (iid p) v takeWord (label f x t) (payment c t) (D*t) := by
  let y := fun w ↦ f (x,v w)
  let chart : Ξ × Block d → Block d := Prod.snd
  have hc : ControlsDistance chart x :=
    ⟨1,zero_lt_one,fun _ _ ↦ by rw [one_mul]⟩
  have h' : Patches (Measure.dirac x) (iid p) y chart takeWord c t := by
    intro δ hδ
    obtain ⟨S,hS,hs⟩ := h δ hδ
    refine ⟨S,hS,?_⟩
    filter_upwards [hs] with n hn
    refine ⟨hn.1,?_⟩
    have he := hn.2
    rw [ae_dirac_eq,Filter.eventually_pure] at he ⊢
    exact he
  exact h'.prices measurable_snd (hf.comp (measurable_const.prodMk hv)) hc hl ht

variable [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M]
    {m₀ : A → M} {X : (ℕ → A) → Frame d}
    {V : ℕ → Type*} [∀ a, MeasurableSpace (V a)] [∀ a, StandardBorelSpace (V a)]

theorem read_frame (hU : Measurable U) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w))) (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal q.s) (hs : 0 ≤ q.s)
    (hf : Measurable f) (h : ∀ t : ℝ, Patches (Measure.dirac x) (iid p) v f takeWord c t)
    (hl : ∀ᵐ w ∂iid p, Mesh.Lower (iid p) (fun w ↦ f (x,v w)) q.D w)
    (hx : BorelFrame X) (hX : ∀ᵐ w ∂iid p, CutRecovery.Lower (X w))
    (h₀ : 0 < k) (hk : k < d) (hu : 0 < q.u) (ht : 0 < t)
    (hp : 0 < q.margin) (hb : payment c q.u = q.boxes)
    (hg : Panels p v X (label f x q.u) q)
    (hn : Neighbors V p v X (label f x t) (q.s+payment c t-q.D*t)) :
    ∃ Q : Y → Frame d, BorelFrame Q ∧ ∀ᵐ w ∂iid p, X w = Q (v w) := by
  have h₁ := cell_prices (h q.u) hf hv hl hu
  rw [hb] at h₁
  have h₂ := cell_prices (h t) hf hv hl ht
  exact from_one_cut hx hX (hn.angles h₂ hv hx hU he hm hi hs) h₀ hk
    (hg.visible h₁ hv hx hX hU he hm hi hs hp)

end Prices

end Shorten
end
