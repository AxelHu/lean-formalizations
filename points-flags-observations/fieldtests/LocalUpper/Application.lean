import LocalUpper.Chart
import LocalUpper.Exact

/-! # Exact dimensions of the projected laws and the original point law -/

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

section Application

open Shorten
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {d k l : ℕ} {f : Ξ × Y → Block d} {X : Ξ × (ℕ → A) → Frame d}
    {R P : Ξ × A → Ξ} {H : Form d (Ξ × A)} {e : Block d} {r : ℝ} {s t g : ℝ}

set_option maxHeartbeats 1400000 in
theorem projected_laws (hU : Measurable U) (hv : Measurable v)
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
    ∀ᵐ x ∂ν, ∀ j : Fin d,
      Readings.ExactDim ((iid p).map (fun y ↦ head j.isLt f v (x,y)))
        (min (j.val.succ:ℝ) (lyapunov e s)) := by
  filter_upwards [all_heads hU hv he hi hs hf hx a hInv hinv hstep hint hmean hd he' hp hI]
    with x h
  intro j
  apply output ((head_m j.isLt hf hv).comp (measurable_const.prodMk measurable_id))
  exact h.mono (fun _ hh ↦ hh j)

variable {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {b : (ℕ → A) → V}

set_option maxHeartbeats 1400000 in
theorem point_law (hU : Measurable U) (hv : Measurable v)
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

    (hb : Measurable b)
    (hc : ∀ᵐ x ∂ν, ∀ᵐ y ∂iid p, ComparableAt (iid p) b (fun z ↦ f (x,v z)) y) :
    Readings.ExactDim ((iid p).map b) (lyapunov e s) := by
  have hh := exact_head hU hv he hi hs hf hx a hInv hinv hstep hint hmean hd he' hp hI
    (show 0 < d by omega) (le_refl d)
  have hle : lyapunov e s ≤ d := by
    rcases hs.eq_or_lt with rfl|h
    · simp [lyapunov]
    rcases lt_or_ge s (prefixSum e (le_refl d)) with ht|ht
    · exact (Nested.critical_positive he' hp h ht).2.le
    exact (full_dimension hp h ht).le
  rw [min_eq_right hle] at hh
  obtain ⟨x,hx',hc'⟩ := (hh.and hc).exists
  exact transfer hb hx' hc'

end Application

end LocalUpper
end
