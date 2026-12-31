import Triangles.Row

/-! # Two tests on the same family of words -/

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

section FreshHeads

open Fibres

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {v : (ℕ → A) → Y} {R : Ξ × A → Ξ} {x : Ξ} {d k l : ℕ}
    {f : Ξ × Y → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {N : ℕ → ℕ} {q : Rates k} {t g r L : ℝ}

def point (f : Ξ × Y → Block d) (v : (ℕ → A) → Y) (x : Ξ × (ℕ → A)) :=
  f (x.1,v x.2)

def head (hk : k ≤ d) (f : Ξ × Y → Block d) (v : (ℕ → A) → Y) (x : Ξ × (ℕ → A)) :=
  start hk (point f v x)

lemma head_m (hk : k ≤ d) (hf : Measurable f) (hv : Measurable v) :
    Measurable (head hk f v) := by
  exact measurable_pi_lambda _ fun i ↦ (measurable_pi_apply (Fin.castLE hk i)).comp
    (hf.comp (measurable_fst.prodMk (hv.comp measurable_snd)))

def Fits {n : ℕ} (D : Form d (Fin n → A)) (f : Ξ × Y → Block d)
    (v : (ℕ → A) → Y) (R : Ξ × A → Ξ) (X : Ξ × (ℕ → A) → Frame d)
    (c : Block d) (α : ℝ) (x : Ξ × (ℕ → A)) : Prop :=
  Sample c α n (X x) (D.K (takeWord n x.2)) (X (fresh R n x))
    (D.s (takeWord n x.2)) (D.b (takeWord n x.2)) (point f v (fresh R n x)) (point f v x)

/-- Every tolerance admits word models with an arbitrarily small growth allowance. -/
def Models (p : Measure A) [IsProbabilityMeasure p]
    (v : (ℕ → A) → Y) (f : Ξ × Y → Block d)
    (R : Ξ × A → Ξ) (X : Ξ × (ℕ → A) → Frame d)
    (c : Block d) (x : Ξ) (N : ℕ → ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ α : ℝ, 0 < α ∧ α < a ∧
    ∃ (D : ∀ i, Form d (Fin (N i) → A)) (G : ℕ → Set (ℕ → A)),
      Mesh.Large (iid p) G ∧ ∀ᶠ i in atTop, ∀ w ∈ G i, Fits (D i) f v R X c α (x,w)

def Form.axesAt {n : ℕ} (D : Form d (Fin n → A)) (α g b : ℝ) :
    Axes d n A where
  K := D.K
  diag := D.s
  size := schedule α g b n
  measurable := D.axes

omit [MeasurableSpace Ξ] [MeasurableSpace Y] in
theorem narrow_image {n : ℕ} {D : Form d (Fin n → A)} {G : Set (ℕ → A)} {α : ℝ}
    (hg : Gaps c g) (hl : l ≤ d) (ht : ∀ i : Fin d, l ≤ i.val → t ≤ c i)
    (hv : axisError d α g n ≤ scale α n)
    (hw : 2*((d:ℝ) * (normAt α n * scale (-t+α) n * normAt α n)) ≤
      scale (Mesh.slackRate d L-t) n)
    (h : ∀ w ∈ G, Fits D f v R X c α (x,w)) :
    Narrow v (fun y ↦ f (x,y)) R (head hl f v) x t L n G := by
  intro w h₁ w' h₂ he
  have hw' : takeWord n w = takeWord n w' := congrArg Prod.fst he
  have hh : start hl (point f v (fresh R n (x,w))) =
      start hl (point f v (fresh R n (x,w'))) := congrArg Prod.snd he
  have hs := h w h₁
  have hs' := h w' h₂
  unfold Fits at hs hs'
  simp only at hs hs'
  rw [← hw'] at hs'
  exact (hs.nearby hg hv hl hs' ht hh).trans hw

end FreshHeads

section BothTests

open Fibres

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {v : (ℕ → A) → Y} {R : Ξ × A → Ξ} {x : Ξ} {d k l : ℕ}
    {f : Ξ × Y → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {N : ℕ → ℕ} {q : Rates k} {t g r L : ℝ}

theorem Models.rows (H : Models p v f R X c x N) (hN : Tendsto N atTop atTop)
    (hf : Measurable f) (h₀ : 0 < g) (hg : Gaps c g)
    (hk : k ≤ d) (he : Split hk q c) :
    Rows p v (fun y ↦ f (x,y)) R (head hk f v) N x q X := by
  intro i j _ hj δ hδ η hη _
  obtain ⟨a,ha,h⟩ := accept d q hδ h₀ hη
  obtain ⟨α,hα,hb,D,G,hG,h'⟩ := H _ ha
  have hu : Measurable (fun y ↦ f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
  refine ⟨fun n ↦ (D n).row hu hk i q η (N n),G,hG,?_⟩
  filter_upwards [h',hN.eventually (h α hα hb)] with n hn hq
  refine ⟨(D n).row_regular hu hk i q η (N n),?_⟩
  intro w hw
  obtain ⟨hleg,hwidth,hgraph,hout⟩ := actual_row (hn w hw) hg he hq i ⟨j.val,hj⟩
  exact ⟨⟨hleg,hwidth⟩,hgraph,hout⟩

omit [MeasurableSpace Ξ] [MeasurableSpace Y] in
theorem Models.aligned (H : Models p v f R X c x N) (hN : Tendsto N atTop atTop)
    (hg : Gaps c g) (hl : l ≤ d) (ht : ∀ i : Fin d, l ≤ i.val → t ≤ c i)
    (hr : 0 < r) (hrg : r < g) (hL : 0 < L) :
    Fibres.Aligned p v (fun y ↦ f (x,y)) R (head hl f v) X N x t r L := by
  intro i j _ δ hδ
  have h₀ : 0 < Mesh.slackRate d L := by unfold Mesh.slackRate; positivity
  have ha : 0 < min ((g-r)/8) (Mesh.slackRate d L/3) :=
    lt_min (div_pos (sub_pos.mpr hrg) (by norm_num)) (div_pos h₀ (by norm_num))
  obtain ⟨α,hα,hb,D,G,hG,h⟩ := H _ ha
  obtain ⟨hh,hl'⟩ := lt_min_iff.mp hb
  have hgap : r+8*α < g := by linarith only [hh]
  let b := c j - c i
  refine ⟨fun n ↦ (D n).axesAt α g b,G,hG,?_⟩
  filter_upwards [h,hN.eventually (tested_angle d b (by linarith : 4*α < g) hδ),
    hN.eventually (tested_strip d b hgap hδ),
    hN.eventually (diam_bound d (by linarith : 3*α < g)),
    hN.eventually (list_width d t (by linarith : 3*α < Mesh.slackRate d L))]
    with n hn h₁ h₂ hv hw
  refine ⟨⟨h₁,(Mesh.depth_pos _ _).le,h₂⟩,?_,narrow_image hg hl ht hv hw hn⟩
  intro w hw
  exact Sample.axes (hn w hw) hg hv i j

end BothTests

end Triangles
end
