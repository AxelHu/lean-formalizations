import LocalUpper.Column
import LocalUpper.Ambient

/-! # Both restrictions on local dimension and the zero-information limit -/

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

section Ceiling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {x : Ω} {d k : ℕ} {Z : Ω → Block d} {D : ℝ}

theorem ambient_at (hz : Measurable Z) :
    ∀ᵐ x ∂μ, LocalUpper.Upper μ Z d x := by
  have he : Module.finrank ℝ (Block d) = d := by
    rw [Module.finrank_pi,Fintype.card_fin]
  have h := ambient (μ.map Z)
  rw [he] at h
  filter_upwards [ae_of_ae_map hz.aemeasurable h] with x hx
  intro u hu
  filter_upwards [hx u hu] with r hr
  rw [Measure.map_apply hz (measurableSet_lt (measurable_id.dist measurable_const)
    measurable_const)] at hr
  exact hr

omit [IsFiniteMeasure μ] in
theorem smaller {D' : ℝ} (h : LocalUpper.Upper μ Z D x) (h' : LocalUpper.Upper μ Z D' x) :
    LocalUpper.Upper μ Z (min D D') x := by
  intro u hu
  rcases min_lt_iff.mp hu with hh|hh
  · exact h u hh
  exact h' u hh

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {v : (ℕ → A) → Y} {R : Ξ × A → Ξ} {x : Ξ}
    {f : Ξ × Y → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {t g α δ η : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {B : Form d (Ξ × A)}
variable [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {U : A × Y → Y} {s : ℝ}

theorem ceiling (hR : Measurable R) (ht : Ergodic (walk R) (ν.prod (iid p)))
    (hf : Measurable f) (hv : Measurable v) (hX : BorelFrame X)
    (he : ∀ᵐ z ∂ν.prod (iid p), StepAt B R X (point f v) z)
    (hi : ∀ i, Integrable (cost B i) (ν.prod (iid p)))
    (hc : ∀ i, (∫ z, cost B i z ∂ν.prod (iid p)) = -c i)
    (hU : Measurable U)
    (hv' : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hi' : Probe.info (iid p) first v = ENNReal.ofReal s)
    (hd : 2 ≤ d) (hp : ∀ i, 0 < c i) (hm : StrictMono c) (hs : 0 < s)
    (htot : s < prefixSum c (le_refl d)) (hk : k ≤ d) :
    ∀ᵐ a ∂ν, ∀ᵐ w ∂iid p,
      LocalUpper.Upper (iid p) (fun y ↦ head hk f v (a,y)) (min (k:ℝ) (lyapunov c s)) w := by
  filter_upwards [critical hR ht hf hv hX he hi hc hU hv' hi' hs.le hd hp hm hs htot hk]
    with a ha
  have hm' : Measurable (fun y ↦ head hk f v (a,y)) :=
    (head_m hk hf hv).comp (measurable_const.prodMk measurable_id)
  filter_upwards [ha,ambient_at hm'] with w hw hw'
  exact smaller hw' hw

end Ceiling

section Zero

variable {Ω Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma nonnegative (Z : Ω → Y) (x : Ω) : Mesh.Lower μ Z 0 x := by
  intro s hs
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with r hr hr'
  change 0 < r at hr
  change r < 1 at hr'
  apply prob_le_one.trans
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((Real.rpow_zero r).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hr hr'.le hs.le))

open Shorten
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y' : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y']
    {v : (ℕ → A) → Y'} {R : Ξ × A → Ξ} {x : Ξ} {d k : ℕ}
    {f : Ξ × Y' → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {t g α δ η : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {B : Form d (Ξ × A)}
variable [Nonempty A] [StandardBorelSpace A] [Nonempty Y'] [StandardBorelSpace Y']
    {U : A × Y' → Y'}

theorem zero (hR : Measurable R) (ht : Ergodic (walk R) (ν.prod (iid p)))
    (hf : Measurable f) (hv : Measurable v) (hX : BorelFrame X)
    (he : ∀ᵐ z ∂ν.prod (iid p), StepAt B R X (point f v) z)
    (hi : ∀ i, Integrable (cost B i) (ν.prod (iid p)))
    (hc : ∀ i, (∫ z, cost B i z ∂ν.prod (iid p)) = -c i)
    (hU : Measurable U)
    (hv' : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hi' : Probe.info (iid p) first v = 0)
    (hd : 2 ≤ d) (hp : ∀ i, 0 < c i) (hm : StrictMono c) (hk : k ≤ d) :
    ∀ᵐ a ∂ν, ∀ᵐ w ∂iid p, ExactAt (iid p) (fun y ↦ head hk f v (a,y)) 0 w := by
  obtain ⟨g,hg,hc'⟩ := common_gap hm hd
  let i : Fin d := ⟨0,by omega⟩
  have h := column hR ht hf hv hX he hi hc hg hc' hU hv'
    (hi'.trans ENNReal.ofReal_zero.symm) le_rfl (hp i)
  rw [payment_zero (c := c) (t := c i)
    (fun j ↦ hm.monotone (Fin.le_def.mpr (Nat.zero_le _))),zero_add,zero_div] at h
  filter_upwards [h] with a ha
  exact ha.mono fun _ hh ↦ ⟨nonnegative _ _,projected hk hh⟩

end Zero

end LocalUpper
end
