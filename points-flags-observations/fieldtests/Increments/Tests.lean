import Increments.Determinant

/-! # Two sufficient observations for pricing all heads -/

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

section Test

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

lemma edge_index (hp : ∀ j, 0 < e j) (hm : StrictMono e)
    (h₁ : prefixSum e i.isLt.le < s) (h₂ : s ≤ prefixSum e i.isLt)
    {j : Fin d} {D : ℝ} (hj : Edge e s D j) : j = i := by
  have h := hj.balance
  rw [Past.at_index hm.monotone] at h
  have hu : s ≤ prefixSum e j.isLt := by
    rw [prefix_succ]
    linarith only [h,mul_le_mul_of_nonneg_right hj.upper (hp j).le]
  have hd : prefixSum e j.isLt.le < s := by
    linarith only [h,mul_lt_mul_of_pos_right hj.lower (hp j)]
  have he : ∀ a b : Fin d, a < b → prefixSum e a.isLt ≤ prefixSum e b.isLt.le := by
    intro a b hab
    rw [← Nested.price_at _ a.isLt,← Nested.price_at _ b.isLt.le]
    exact Nested.price_increasing hp hab
  rcases lt_trichotomy j i with h|h|h
  · exact (h₁.not_ge (hu.trans (he _ _ h))).elim
  · exact h
  exact (hd.not_ge (h₂.trans (he _ _ h))).elim

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem both
    (hf : Measurable f) (hv : Measurable v)
    (a : Code p ν ξ R) (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hp : ∀ i, 0 < e i)
    (hl : ENNReal.ofReal (prefixSum e i.isLt.le) ≤ value ν p f v i.val)
    (hr : ENNReal.ofReal s ≤ value ν p f v (i.val+1)) (k : ℕ) (h : k ≤ d) :
    ENNReal.ofReal (min s (prefixSum e h)) ≤
      Probe.info (ν.prod (iid p)) letter (fun x ↦ (x.1,head h f v x)) := by
  have C := costs hf hv a hInv hinv hstep hint hmean hp
  rw [← value_at _ _ _ _ h]
  rw [← Nested.price_at _ i.isLt.le] at hl
  exact C.two (i := i) hl hr h

theorem formula (hv : Measurable v)
    (hi : Probe.info (iid p) first v = ENNReal.ofReal s)
    (hf : Measurable f)
    (a : Code p ν ξ R)
    (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hp : ∀ i, 0 < e i)
    (hl : ENNReal.ofReal (prefixSum e i.isLt.le) ≤ value ν p f v i.val)
    (hr : ENNReal.ofReal s ≤ value ν p f v (i.val+1)) (k : ℕ) (h : k ≤ d) :
    value ν p f v k = ENNReal.ofReal (min s (prefixSum e h)) := by
  refine le_antisymm ?_ ?_
  · have hm := data_processing ν p hf hv h
    have hn := Increments.prefix_bound hf hv a hInv hinv hstep hint hmean hp h
    rw [hi] at hm
    rcases le_total s (prefixSum e h) with h'|h'
    · rw [min_eq_left h']
      exact hm
    rw [min_eq_right h']
    exact hn
  rw [value_at _ _ _ _ h]
  exact both hf hv a hInv hinv hstep hint hmean hp hl hr k h

set_option maxHeartbeats 1500000 in
theorem dimensions (hU : Measurable U) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hi : Probe.info (iid p) first v = ENNReal.ofReal s) (hs : 0 ≤ s)
    (hf : Measurable f)
    (hx : BorelFrame X) (a : Code p ν ξ R)
    (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hd : 2 ≤ d) (he' : StrictMono e) (hp : ∀ i, 0 < e i)
    (hl : ENNReal.ofReal (prefixSum e i.isLt.le) ≤ value ν p f v i.val)
    (hr : ENNReal.ofReal s ≤ value ν p f v (i.val+1)) :
    ∀ᵐ x ∂ν, ∀ j : Fin d,
      Readings.ExactDim ((iid p).map (fun y ↦ head j.isLt f v (x,y)))
        (min (j.val.succ:ℝ) (lyapunov e s)) :=
  LocalUpper.projected_laws hU hv he hi hs hf hx a hInv hinv hstep hint hmean hd he' hp
    (fun k _ ↦ both hf hv a hInv hinv hstep hint hmean hp hl hr k)

end Test

end Increments
end
