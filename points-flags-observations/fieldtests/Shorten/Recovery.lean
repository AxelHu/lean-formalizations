import Shorten.Prices
import Past.Deficit

/-! # An intrinsic critical theorem for measurable point recursions -/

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

section Recover

open Past
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {d k l : ℕ} {f : Ξ × Y → Block d} {X : Ξ × (ℕ → A) → Frame d}
    {R P : Ξ × A → Ξ} {H : Form d (Ξ × A)} {e : Block d} {q : Rates k} {s t g : ℝ}

set_option maxHeartbeats 1900000 in
theorem two_scales (hU : Measurable U) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hi : Probe.info (iid p) first v = ENNReal.ofReal q.s) (hs : 0 ≤ q.s)
    (hf : Measurable f)
    (hl : ∀ᵐ x ∂ν.prod (iid p), Mesh.Lower (iid p) (fun w ↦ f (x.1,v w)) q.D x.2)
    (hx : BorelFrame X) (a : Code p ν ξ R)
    (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hg : 0 < g) (gaps : Gaps e g)
    (h₀ : 0 < k) (hk : k < d) (hu : 0 < q.u) (ht : 0 < t)
    (hp : 0 < q.margin) (hb : payment e q.u = q.boxes)
    (hc : q.c ≤ q.t) (hu' : q.u ≤ q.t) (hsplit : Split hk.le q e)
    (hP : ∀ᵐ x ∂ν.prod (iid p), Mesh.Lower (iid p)
      (fun w ↦ head hk.le f v (x.1,w)) q.q x.2)
    (hh : l ≤ d) (ht' : ∀ i : Fin d, l ≤ i.val → t ≤ e i)
    (hnd : Adjacent p ν hh X f v)
    (hbill : q.s + payment e t ≤ q.D*t) :
    ∀ᵐ a ∂ν, ∃ Q : Y → Frame d, BorelFrame Q ∧ ∀ᵐ w ∂iid p, X (a,w) = Q (v w) := by
  let m : A → Unit := fun _ ↦ ()
  have hm : Measurable m := measurable_const
  have hi' : excess (iid p) (marks m) first v = ENNReal.ofReal q.s := by
    rw [Probe.trivial_base (measurable_marks hm) measurable_first hv,hi]
  have hR := a.measurable
  have hν := a.stationary
  have herg := a.ergodic
  have hboxes := covers hR herg hf hv hx hstep hint hmean hg gaps
  obtain ⟨S,hS,models⟩ := all_models hR herg hf hv hx hstep hint hmean
  have C := headChart hh hR hInv (a.backward hinv) hf hv hstep
  have W := triangular (head hh f v) hstep hint
  have hX : ∀ᵐ w ∂ν.prod (iid p), CutRecovery.Lower (X w) :=
    hstep.mono fun _ h' ↦ h'.first
  obtain ⟨b₀,hb₀,hcap⟩ := Signal.simple_caps C hR hν herg hx
    (fun _ _ h ↦ W.adjacent (C.record hR hν) hX h) (hnd.unreadable hx hf hv) (half_pos hg)
  have hgap : q.s+payment e t-q.D*t < b₀-b₀/2 := by linarith only [hbill,hb₀]
  have hT := head_m hk.le hf hv
  obtain ⟨N,hN,hsel⟩ := select_reference hR hν hT hP hc hcap hS
  filter_upwards [hsel,hboxes,Measure.ae_ae_of_ae_prod hl,Measure.ae_ae_of_ae_prod hX]
    with x hm' hbox hd hxl
  have geom := models N x hm'.2.2
  have rows := geom.rows hN hf hg gaps hk.le hsplit
  have aligned := geom.aligned hN gaps hh ht' (half_pos hg) (half_lt_self hg) (half_pos hb₀)
  have hu₁ : Measurable (fun y ↦ f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
  have hx₁ : BorelFrame (fun w ↦ X (x,w)) :=
    fun i j ↦ (hx i j).comp (measurable_const.prodMk measurable_id)
  have h₁ := rows.panels hu₁ hR hT hu' hN hm'.1
  have h₂ := aligned.neighbors hR (head_m hh hf hv) hu₁ hx hN hm'.2.1 (half_pos hb₀) hgap
  exact read_frame hU hv he hm hi' hs hf hbox hd hx₁ hxl h₀ hk hu ht hp hb h₁ h₂

end Recover

section Deficit

open Past
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {d k l : ℕ} {f : Ξ × Y → Block d} {X : Ξ × (ℕ → A) → Frame d}
    {R P : Ξ × A → Ξ} {H : Form d (Ξ × A)} {e : Block d} {q : Rates k} {s t g : ℝ}

set_option maxHeartbeats 1500000 in
theorem critical (hU : Measurable U) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hi : Probe.info (iid p) first v = ENNReal.ofReal s) (hs : 0 < s)
    (hf : Measurable f)
    (hl : ∀ᵐ x ∂ν.prod (iid p), Mesh.Lower (iid p) (fun w ↦ f (x.1,v w)) (lyapunov e s) x.2)
    (hx : BorelFrame X) (a : Code p ν ξ R)
    (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hd : 2 ≤ d) (he' : StrictMono e) (hp : ∀ i, 0 < e i)
    (hsub : s < prefixSum e (le_refl d))
    (hP : ∀ (k : ℕ) (_ : 0 < k) (hk : k < d), ∀ᵐ x ∂ν.prod (iid p),
      Mesh.Lower (iid p) (fun w ↦ head hk.le f v (x.1,w)) (min (k:ℝ) (lyapunov e s)) x.2)
    (hn : ∀ l : Fin d, prefixSum e l.isLt.le < s → Edge e s (lyapunov e s) l →
      Adjacent p ν l.isLt.le X f v) :
    ∀ᵐ a ∂ν, ∃ Q : Y → Frame d, BorelFrame Q ∧ ∀ᵐ w ∂iid p, X (a,w) = Q (v w) := by
  obtain ⟨g,hg,hgaps⟩ := common_gap he' hd
  obtain ⟨l,hl',edge⟩ := locate he'.monotone hp hs hsub
  obtain ⟨i,j,hij,hpos⟩ := cut hd he' edge
  have hk : 0 < j.val := by omega
  have hf₀ : floorIndex j ≤ j := Fin.le_def.mpr (Nat.zero_le _)
  exact two_scales (q := plan e s (lyapunov e s) i j) (t := e l)
    hU hv he hi hs.le hf hl hx a hInv hinv hstep hint hmean
    hg hgaps hk j.isLt (hp i) (hp l) hpos (before he'.monotone hij) (he'.monotone hf₀)
    (he'.monotone (show i ≤ j from Fin.le_def.mpr (by omega)))
    (Past.split he'.monotone _ _ _ _) (hP j.val hk j.isLt)
    l.isLt.le (fun m hm ↦ he'.monotone (Fin.le_def.mpr hm))
    (hn l hl' edge) edge.balance.le

end Deficit

end Shorten
end
