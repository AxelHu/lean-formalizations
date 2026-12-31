import Increments.Data
import Increments.Bounds
import LocalUpper.Application

/-! # The determinant bound and the critical dimension of every projection -/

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

section Equalities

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

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem prefix_bound
    (hf : Measurable f) (hv : Measurable v)
    (a : Code p ν ξ R) (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hp : ∀ i, 0 < e i) (h : k ≤ d) :
    value ν p f v k ≤ ENNReal.ofReal (prefixSum e h) := by
  have C := costs hf hv a hInv hinv hstep hint hmean hp
  rw [← Nested.price_at _ h]
  exact C.bound h

theorem determinant
    (hf : Measurable f) (hv : Measurable v)
    (a : Code p ν ξ R) (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hp : ∀ i, 0 < e i)
    {g : Ξ × Block d → Y} (hg : Measurable g)
    (h : ∀ᵐ x ∂ν.prod (iid p), g (x.1,point f v x) = v x.2) :
    Probe.info (iid p) first v ≤ ENNReal.ofReal (prefixSum e (le_refl d)) := by
  rw [← complete hf hv hg h]
  exact prefix_bound hf hv a hInv hinv hstep hint hmean hp _

omit [Nonempty Y] [StandardBorelSpace Y] in
theorem complete_chain
    (hf : Measurable f) (hv : Measurable v)
    (a : Code p ν ξ R) (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hp : ∀ i, 0 < e i)
    (h : ENNReal.ofReal (prefixSum e (le_refl d)) ≤ value ν p f v d) (hk : k ≤ d) :
    value ν p f v k = ENNReal.ofReal (prefixSum e hk) := by
  have C := costs hf hv a hInv hinv hstep hint hmean hp
  rw [← Nested.price_at e (le_refl d)] at h
  rw [← Nested.price_at _ hk]
  exact le_antisymm (C.bound hk) (C.on_left (le_refl d) hk h)

theorem determinant_case
    (hf : Measurable f) (hv : Measurable v)
    (a : Code p ν ξ R) (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hp : ∀ i, 0 < e i) (hx : BorelFrame X) (he : StrictMono e)
    {g : Ξ × Block d → Y} (hg : Measurable g)
    (h : ∀ᵐ x ∂ν.prod (iid p), g (x.1,point f v x) = v x.2)
    (hi : ENNReal.ofReal (prefixSum e (le_refl d)) ≤ Probe.info (iid p) first v)
    (hk : 0 < k) (hkd : k ≤ d) :
    ∀ᵐ x ∂ν, Readings.ExactDim ((iid p).map (fun w ↦ head hkd f v (x,w))) k := by
  rw [← complete hf hv hg h] at hi
  have hc (j : ℕ) (_ : 0 < j) (hj : j ≤ d) :
      ENNReal.ofReal (prefixSum e hj) ≤ value ν p f v j :=
    (complete_chain hf hv a hInv hinv hstep hint hmean hp hi hj).ge
  have hh := LocalUpper.full_exact hv hf hx a hInv hinv hstep hint hmean he hp
    (fun j h₁ h₂ ↦ (hc j h₁ h₂).trans_eq (value_at ν p _ _ h₂)) hk hkd
  exact hh.mono fun _ hh' ↦ LocalUpper.output
    ((head_m hkd hf hv).comp (measurable_const.prodMk measurable_id)) hh'

end Equalities

end Increments
end
