import Increments.Scalar

/-! # The price of a one-coordinate refinement -/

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

section Chain

variable {Ω A Y V : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace V] [StandardBorelSpace Y]
    [StandardBorelSpace V] [Nonempty V] [StandardBorelSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → V}

theorem refinement (hv : Measurable v) (ha : Measurable a) (hg : Measurable g)
    {p : V → Y} (hp : Measurable p) (he : ∀ᵐ x ∂μ, p (g x) = v x) :
    Probe.info μ a g = Probe.info μ a v + excess μ v a g := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) ha.aemeasurable
  let K := Kernel.const Y (μ.map a)
  have h := refine_factor hg ha hp he K
  have hk : K.comap p hp = Kernel.const V (μ.map a) := by
    ext x s
    rw [Kernel.comap_apply,Kernel.const_apply,Kernel.const_apply]
  rw [hk,excess_gap hg K] at h
  unfold K at h
  rw [FlagRecovery.Decoder.given,FlagRecovery.Decoder.given,
    Measure.compProd_const,Measure.compProd_const] at h
  rw [Nested.flip ha hg,Nested.flip ha hv]
  exact h

theorem less (hv : Measurable v) (ha : Measurable a) (hg : Measurable g)
    {p : V → Y} (hp : Measurable p) (he : ∀ᵐ x ∂μ, p (g x) = v x) :
    Probe.info μ a v ≤ Probe.info μ a g := by
  rw [refinement hv ha hg hp he]
  exact le_self_add

variable [Nonempty Y] [Nonempty A]

theorem split (hv : Measurable v) (ha : Measurable a) (hg : Measurable g) :
    Probe.info μ a (fun x ↦ (v x,g x)) =
      Probe.info μ a v + Wagers.channel μ v g a (posterior μ v a) := by
  have h₀ : FlagRecovery.Decoder.given μ v a (posterior μ v a) = 0 := by
    rw [FlagRecovery.Decoder.given,joint_posterior ha,klDiv_self]
  have he : ∀ᵐ x ∂μ, (v x,g x).1 = v x := ae_of_all _ fun _ ↦ rfl
  have h := refine_factor (hv.prodMk hg) ha measurable_fst he (posterior μ v a)
  rw [excess_gap (hv.prodMk hg) _,h₀,zero_add] at h
  rw [refinement hv ha (hv.prodMk hg) measurable_fst he,← h]
  unfold Wagers.channel Wagers.independent
  dsimp only
  rw [Measure.fst_map_prodMk ha]
  rfl

end Chain

section Expense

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

def step (i : Fin d) (f : Ξ × Y → Block d) (v : (ℕ → A) → Y) (x : Ξ × (ℕ → A)) :=
  point f v x i

omit [Nonempty A] [StandardBorelSpace A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Ξ] [Nonempty Ξ] in
lemma step_m (hf : Measurable f) (hv : Measurable v) (i : Fin d) :
    Measurable (step i f v) :=
  (measurable_pi_apply i).comp (hf.comp (measurable_fst.prodMk (hv.comp measurable_snd)))

set_option maxHeartbeats 1500000 in
omit [StandardBorelSpace Y] [Nonempty Y] in
theorem expense
    (hf : Measurable f) (hv : Measurable v)
    (a : Code p ν ξ R) (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hp : ∀ i, 0 < e i) (i : Fin d) :
    Wagers.channel (ν.prod (iid p)) (key (head i.isLt.le f v)) (step i f v) letter
      (posterior (ν.prod (iid p)) (key (head i.isLt.le f v)) letter) ≤
        ENNReal.ofReal (e i) := by
  let C := headChart i.isLt.le a.measurable hInv (a.backward hinv) hf hv hstep
  have hm : (∫ x, -cost H i x ∂ν.prod (iid p)) ≤ e i := by
    rw [integral_neg,hmean,neg_neg]
  have hh := capacity (C.record a.measurable a.stationary) a.ergodic (update_m H i)
    (step_m hf hv i) (cost_m H i).neg (hint i).neg hm (hstep.mono fun _ h ↦ control h i)
  simpa only [Module.finrank_self,Nat.cast_one,one_mul,max_eq_right (hp i).le] using hh

end Expense

end Increments
end
