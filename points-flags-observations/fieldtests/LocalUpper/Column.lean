import LocalUpper.Grid
import LocalUpper.Cover
import LocalUpper.Radii

/-! # An upper bound for the full column and its projections -/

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

section Column

open Shorten
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {v : (ℕ → A) → Y} {R : Ξ × A → Ξ} {x : Ξ} {d : ℕ}
    {f : Ξ × Y → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {t g α δ η : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {B : Form d (Ξ × A)}
variable [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {U : A × Y → Y} {s : ℝ}

theorem at_depth (hR : Measurable R) (ht : Ergodic (walk R) (ν.prod (iid p)))
    (hf : Measurable f) (hv : Measurable v) (hX : BorelFrame X)
    (he : ∀ᵐ z ∂ν.prod (iid p), StepAt B R X (point f v) z)
    (hi : ∀ i, Integrable (cost B i) (ν.prod (iid p)))
    (hc : ∀ i, (∫ z, cost B i z ∂ν.prod (iid p)) = -c i)
    (hg : 0 < g) (hc' : Gaps c g)
    (hU : Measurable U)
    (hv' : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hi' : Probe.info (iid p) first v = ENNReal.ofReal s) (hs : 0 ≤ s)
    (hη : 0 < η) (t : ℝ) :
    ∀ᵐ a ∂ν, ∀ᵐ w ∂iid p, Frequent fun n ↦
      mass (-(s+payment c t+4*η)*n) ≤
        iid p {y | dist (f (a,v y)) (f (a,v w)) < depth t n} := by
  filter_upwards [boxes_often hR ht hf hv hX he hi hc hg hc' hη t] with a ha
  obtain ⟨G,hG,he'⟩ := ha
  filter_upwards [hG,on_enclosures hv hU hv' hi' hs hf hη he'] with x hx hx'
  exact hx.imply hx'

theorem column (hR : Measurable R) (ht : Ergodic (walk R) (ν.prod (iid p)))
    (hf : Measurable f) (hv : Measurable v) (hX : BorelFrame X)
    (he : ∀ᵐ z ∂ν.prod (iid p), StepAt B R X (point f v) z)
    (hi : ∀ i, Integrable (cost B i) (ν.prod (iid p)))
    (hc : ∀ i, (∫ z, cost B i z ∂ν.prod (iid p)) = -c i)
    (hg : 0 < g) (hc' : Gaps c g)
    (hU : Measurable U)
    (hv' : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hi' : Probe.info (iid p) first v = ENNReal.ofReal s) (hs : 0 ≤ s)
    (ht' : 0 < t) :
    ∀ᵐ a ∂ν, ∀ᵐ w ∂iid p,
      LocalUpper.Upper (iid p) (fun y ↦ f (a,v y)) ((s+payment c t)/t) w := by
  have hall (j : ℕ) := at_depth hR ht hf hv hX he hi hc hg hc' hU hv' hi' hs
    (by positivity : 0 < 1 / (j+1:ℝ)) t
  have hb : 0 ≤ payment c t := Finset.sum_nonneg (fun _ _ ↦ le_max_right _ _)
  filter_upwards [ae_all_iff.mpr hall] with a ha
  filter_upwards [ae_all_iff.mpr ha] with w hw
  intro u hu
  have hu' := (div_lt_iff₀ ht').mp hu
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0 < (u*t-(s+payment c t))/4 by linarith)
  exact upper_at ht' (by positivity) (by linarith only [hj]) (hw j)

end Column

section Heads

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {x : Ω} {d k : ℕ} {Z : Ω → Block d} {D : ℝ}

omit [IsFiniteMeasure μ] in
theorem projected (h : k ≤ d) (hu : LocalUpper.Upper μ Z D x) :
    LocalUpper.Upper μ (fun y ↦ start h (Z y)) D x := by
  intro u h₀
  filter_upwards [hu u h₀,self_mem_nhdsWithin] with r hr hr'
  apply hr.trans
  apply measure_mono
  intro y hy
  change dist (Z y) (Z x) < r at hy
  refine lt_of_le_of_lt ?_ hy
  exact (dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist _ _ (Fin.castLE h i)

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {v : (ℕ → A) → Y} {R : Ξ × A → Ξ} {x : Ξ}
    {f : Ξ × Y → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {t g α δ η : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {B : Form d (Ξ × A)}
variable [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {U : A × Y → Y} {s : ℝ}

theorem critical (hR : Measurable R) (ht : Ergodic (walk R) (ν.prod (iid p)))
    (hf : Measurable f) (hv : Measurable v) (hX : BorelFrame X)
    (he : ∀ᵐ z ∂ν.prod (iid p), StepAt B R X (point f v) z)
    (hi : ∀ i, Integrable (cost B i) (ν.prod (iid p)))
    (hc : ∀ i, (∫ z, cost B i z ∂ν.prod (iid p)) = -c i)
    (hU : Measurable U)
    (hv' : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hi' : Probe.info (iid p) first v = ENNReal.ofReal s) (hs : 0 ≤ s)
    (hd : 2 ≤ d) (hp : ∀ i, 0 < c i) (hm : StrictMono c) (hs' : 0 < s)
    (htot : s < prefixSum c (le_refl d)) (hk : k ≤ d) :
    ∀ᵐ a ∂ν, ∀ᵐ w ∂iid p,
      LocalUpper.Upper (iid p) (fun y ↦ head hk f v (a,y)) (lyapunov c s) w := by
  obtain ⟨l,_,edge⟩ := locate hm.monotone hp hs' htot
  obtain ⟨g,hg,hc'⟩ := common_gap hm hd
  have hu := column hR ht hf hv hX he hi hc hg hc' hU hv' hi' hs (hp l)
  rw [edge.balance,mul_div_cancel_right₀ _ (hp l).ne'] at hu
  filter_upwards [hu] with a ha
  exact ha.mono fun _ h ↦ projected hk h

end Heads

end LocalUpper
end
