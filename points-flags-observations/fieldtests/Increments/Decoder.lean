import Increments.Tests

/-! # Recovery of the geometric flag with a single conditional variation test -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Increments
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past
open Likelihood

section Decode

open Shorten
open Past
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {d k l : ℕ} {f : Ξ × Y → Block d} {X : Ξ × (ℕ → A) → Frame d}
    {R P : Ξ × A → Ξ} {H : Form d (Ξ × A)} {e : Block d} {q : Rates k} {s t g : ℝ}
    {i : Fin d}
    {J : Ξ → Frame d} {W : (ℕ → A) → Frame d}

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1800000 in
theorem decode (hU : Measurable U) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hi : Probe.info (iid p) first v = ENNReal.ofReal s) (hs : 0 < s)
    (hf : Measurable f)
    (hx : BorelFrame X) (a : Code p ν ξ R)
    (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hd : 2 ≤ d) (he' : StrictMono e) (hp : ∀ i, 0 < e i)
    (hl : ENNReal.ofReal (prefixSum e i.isLt.le) ≤ value ν p f v i.val)
    (hr : ENNReal.ofReal s ≤ value ν p f v (i.val+1))
    (htot : s < prefixSum e (le_refl d))
    (h₁ : prefixSum e i.isLt.le < s) (h₂ : s ≤ prefixSum e i.isLt)
    (hn : Adjacent p ν i.isLt.le X f v)
    (ht : ∀ᵐ x ∂ν.prod (iid p), ∀ j, plane (W x.2) j = plane (J x.1 * X x) j) :
    ∃ V : Y → Frame d, BorelFrame V ∧ Measurable (fun y ↦ flag (V y)) ∧
      (∀ᵐ w ∂iid p, ∀ i, plane (W w) i = plane (V (v w)) i) ∧
      Probe.info (iid p) first (fun w ↦ (v w,flag (W w))) = ENNReal.ofReal s ∧
      ∀ {Z : Type u} [MeasurableSpace Z] (b : (ℕ → A) → Z), Measurable b →
        Probe.info (iid p) b (fun w ↦ (v w,flag (W w))) = Probe.info (iid p) b v := by
  have hI := both hf hv a hInv hinv hstep hint hmean hp hl hr
  have all_heads (k : ℕ) (hk : 0 < k) (h : k ≤ d) :=
    Nested.heads hf hv hs hx a hInv hinv hstep hint hmean he' hp htot
      (fun k _ ↦ hI k) hk h
  have hfull := all_heads d (show 0 < d by omega) (le_refl d)
  rw [min_eq_right (Nested.critical_positive he' hp hs htot).2.le] at hfull
  have hh : ∀ j : Fin d, prefixSum e j.isLt.le < s → Edge e s (lyapunov e s) j →
      Adjacent p ν j.isLt.le X f v := by
    intro j _ hj
    rw [edge_index hp he' h₁ h₂ hj]
    exact hn
  obtain ⟨V,hV,hm,hpl,hjoint⟩ := point_flag (J := J) (W := W) hU hv he hi hs hf hfull
    hx a hInv hinv hstep hint hmean hd he' hp htot
    (fun k hk h ↦ all_heads k hk h.le) hh
    (ht.mono fun _ h ↦ flag_iff.mp (flag_planes.mpr h))
  refine ⟨V,hV,hm,hpl,hjoint,?_⟩
  intro Z _ b hb
  exact graph hb hv hm (hpl.mono fun _ h ↦ flag_planes.mpr h)

end Decode

end Increments
end
