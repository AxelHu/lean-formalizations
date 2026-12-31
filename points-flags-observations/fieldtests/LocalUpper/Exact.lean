import LocalUpper.Full

/-! # All projected dimensions from one-step lower bounds -/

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

section Exact

open Shorten
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {d k l : ℕ} {f : Ξ × Y → Block d} {X : Ξ × (ℕ → A) → Frame d}
    {R P : Ξ × A → Ξ} {H : Form d (Ξ × A)} {e : Block d} {r : ℝ} {s t g : ℝ}

set_option maxHeartbeats 1500000 in
theorem exact_head (hU : Measurable U) (hv : Measurable v)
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
    (hI : ∀ (k : ℕ) (_ : 0 < k) (hk : k ≤ d),
      ENNReal.ofReal (min s (prefixSum e hk)) ≤
        Probe.info (ν.prod (iid p)) letter (fun x ↦ (x.1,head hk f v x)))
    (hk : 0 < k) (h : k ≤ d) :
    ∀ᵐ x ∂ν, ∀ᵐ w ∂iid p,
      ExactAt (iid p) (fun y ↦ head h f v (x,y)) (min (k:ℝ) (lyapunov e s)) w := by
  rcases hs.eq_or_lt with h₀|hs
  · subst s
    rw [ENNReal.ofReal_zero] at hi
    rw [show lyapunov e 0 = 0 by simp [lyapunov],min_eq_right (Nat.cast_nonneg _)]
    exact zero a.measurable a.ergodic hf hv hx hstep hint hmean hU he hi hd hp he' h
  rcases lt_or_ge s (prefixSum e (le_refl d)) with ht|ht
  · have hl := Nested.heads hf hv hs hx a hInv hinv hstep hint hmean he' hp ht hI hk h
    have hu := ceiling a.measurable a.ergodic hf hv hx hstep hint hmean
      hU he hi hd hp he' hs ht h
    filter_upwards [Measure.ae_ae_of_ae_prod hl,hu] with x hl' hu'
    exact hl'.and hu'
  rw [full_dimension hp hs ht,min_eq_left (Nat.cast_le.mpr h)]
  refine full_exact hv hf hx a hInv hinv hstep hint hmean he' hp ?_ hk h
  intro j hj h
  have hle := Nested.price_increasing hp h
  rw [Nested.price_at _ h,Nested.price_at _ (le_refl d)] at hle
  have h₁ := hI j hj h
  rwa [min_eq_right (hle.trans ht)] at h₁

set_option maxHeartbeats 1400000 in
theorem all_heads (hU : Measurable U) (hv : Measurable v)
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
    (hI : ∀ (k : ℕ) (_ : 0 < k) (hk : k ≤ d),
      ENNReal.ofReal (min s (prefixSum e hk)) ≤
        Probe.info (ν.prod (iid p)) letter (fun x ↦ (x.1,head hk f v x))) :
    ∀ᵐ x ∂ν, ∀ᵐ w ∂iid p, ∀ j : Fin d,
      ExactAt (iid p) (fun y ↦ head j.isLt f v (x,y))
        (min (j.val.succ:ℝ) (lyapunov e s)) w := by
  have h (j : Fin d) := exact_head hU hv he hi hs hf hx a hInv hinv hstep hint hmean
    hd he' hp hI (Nat.succ_pos _) j.isLt
  filter_upwards [ae_all_iff.mpr h] with x hh
  exact ae_all_iff.mpr hh

end Exact

end LocalUpper
end
