import Increments.Value
import Increments.Loss

/-! # Comparison with the one-letter information of the point -/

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

section Data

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
theorem costs
    (hf : Measurable f) (hv : Measurable v)
    (a : Code p ν ξ R) (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hp : ∀ i, 0 < e i) : Costs e (value ν p f v) :=
  ⟨hp,base ν p hf hv,ordered_heads ν p hf hv,
    advance hf hv a hInv hinv hstep hint hmean hp⟩

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Ξ] [Nonempty Ξ]
  [StandardBorelSpace Y] [Nonempty Y] in
lemma reference (ν : Measure Ξ) [IsProbabilityMeasure ν] (p : Measure A) [IsProbabilityMeasure p]
    (hv : Measurable v) :
    Probe.info (ν.prod (iid p)) letter (observation v) = Probe.info (iid p) first v := by
  rw [Nested.flip measurable_letter (observed hv),Nested.flip measurable_first hv]
  exact reference_information ν hv measurable_first

omit [Nonempty A] in
theorem data_processing (ν : Measure Ξ) [IsProbabilityMeasure ν] (p : Measure A)
    [IsProbabilityMeasure p] (hf : Measurable f) (hv : Measurable v) (h : k ≤ d) :
    value ν p f v k ≤ Probe.info (iid p) first v := by
  rw [value_at _ _ _ _ h,← reference ν p hv]
  refine less (key_m (head_m h hf hv)) measurable_letter (observed hv)
    (p := fun z ↦ (z.1,start h (f z))) ?_ ?_
  · exact measurable_fst.prodMk (start_m _ hf)
  exact ae_of_all _ fun _ ↦ rfl

omit [Nonempty A] in
theorem complete (hf : Measurable f) (hv : Measurable v)
    {g : Ξ × Block d → Y} (hg : Measurable g)
    (h : ∀ᵐ x ∂ν.prod (iid p), g (x.1,point f v x) = v x.2) :
    value ν p f v d = Probe.info (iid p) first v := by
  refine le_antisymm (data_processing ν p hf hv (le_refl d)) ?_
  rw [value_at _ _ _ _ (le_refl d),← reference ν p hv]
  refine less (observed hv) measurable_letter (key_m (head_m (le_refl d) hf hv))
    (measurable_fst.prodMk hg) ?_
  exact h.mono fun _ hx ↦ Prod.ext rfl hx

end Data

end Increments
end
