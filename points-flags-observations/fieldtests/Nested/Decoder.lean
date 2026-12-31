import Nested.Reference

/-! # The flag decoder with no dimension assumptions -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Nested
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past

section Decoder

open Past Shorten
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {d k l : ℕ} {f : Ξ × Y → Block d} {X : Ξ × (ℕ → A) → Frame d}
    {R P : Ξ × A → Ξ} {H : Form d (Ξ × A)} {e : Block d} {q : Rates k} {s t g : ℝ}
    {J : Ξ → Frame d} {W : (ℕ → A) → Frame d}

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1500000 in
theorem from_information (hU : Measurable U) (hv : Measurable v)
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
    (hsub : s < prefixSum e (le_refl d))
    (hI : ∀ (k : ℕ) (_ : 0 < k) (hk : k ≤ d),
      ENNReal.ofReal (min s (prefixSum e hk)) ≤
        Probe.info (ν.prod (iid p)) letter (fun x ↦ (x.1,head hk f v x)))
    (hn : ∀ l : Fin d, prefixSum e l.isLt.le < s →
      DenseFibres p ν l.isLt.le X f v)
    (ht : ∀ᵐ x ∂ν.prod (iid p), ∀ j, plane (W x.2) j = plane (J x.1 * X x) j) :
    ∃ V : Y → Frame d, BorelFrame V ∧ Measurable (fun y ↦ flag (V y)) ∧
      (∀ᵐ w ∂iid p, ∀ i, plane (W w) i = plane (V (v w)) i) ∧
      Probe.info (iid p) first (fun w ↦ (v w,flag (W w))) = ENNReal.ofReal s ∧
      ∀ {Z : Type u} [MeasurableSpace Z] (b : (ℕ → A) → Z), Measurable b →
        Probe.info (iid p) b (fun w ↦ (v w,flag (W w))) = Probe.info (iid p) b v := by
  have all_heads (k : ℕ) (hk : 0 < k) (h : k ≤ d) :=
    heads hf hv hs hx a hInv hinv hstep hint hmean he' hp hsub hI hk h
  have hl := all_heads d (lt_of_lt_of_le (by decide : 0 < 2) hd) (le_refl d)
  rw [min_eq_right (critical_positive he' hp hs hsub).2.le] at hl
  exact Shorten.from_dense (J := J) (W := W) hU hv he hi hs hf hl hx a hInv hinv
    hstep hint hmean hd he' hp hsub (fun k hk h ↦ all_heads k hk h.le) hn ht

end Decoder

end Nested
end
