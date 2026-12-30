import AdaptiveReading
import PosteriorPolygon

/-! ### StopError -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost FlagRecovery.Polygon

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}

variable {T : Ω → Ω} {p : Measure A} [IsProbabilityMeasure p]

variable {H : (Y × A) × Z → Z}

namespace Plan

variable (D : Plan A B)


omit [IsProbabilityMeasure μ] in
lemma unfinished (hT : Measurable T) (ha : Measurable a) (hv : Measurable v)
    (hg : Measurable g) {b : B} {n : ℕ}
    {G : Set ((Y × B) × Z)} (hG : MeasurableSet G)
    (h : ∀ᵐ w ∂μ, D.state T a n b w ∉ D.live →
      ((v w,D.state T a n b w),g w) ∈ G) :
    n * (μ.map fun w ↦ ((v w,D.state T a n b w),g w)) Gᶜ ≤ D.work μ T a n b := by
  have hm : Measurable (D.state T a n b) := (D.state_map hT ha n).comp measurable_prodMk_left
  have hc : Measurable (fun w ↦ (D.steps T a n b w : ℝ≥0∞)) :=
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ≥0∞))).comp
      ((D.steps_map hT ha n).comp measurable_prodMk_left)
  rw [Measure.map_apply ((hv.prodMk hm).prodMk hg) hG.compl]
  refine le_trans ?_ (mul_meas_ge_le_lintegral hc n)
  apply mul_le_mul_right
  apply measure_mono_ae
  filter_upwards [h] with w hw
  intro h'
  have hl : D.state T a n b w ∈ D.live := Classical.byContradiction fun h0 ↦ h' (hw h0)
  exact (congrArg (fun m : ℕ ↦ (m : ℝ≥0∞)) (D.active T a n b w hl)).ge

end Plan

end FlagRecovery.Stopped
end

/-! ### StopResidual -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost FlagRecovery.Polygon

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace Z] [Nonempty Z]

variable {T : Ω → Ω} {p : Measure A} [IsProbabilityMeasure p]

variable {H : (Y × A) × Z → Z}

namespace Plan

variable (D : Plan A B)


omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [Nonempty B] in
theorem residual_zero (Y₀ : Record μ v T a) (hg : Measurable g)
    {b : B} {R : ℝ≥0∞} (hR : R ≠ ∞)
    (hw : ∀ n, D.work μ T a n b ≤ R)
    {E : Set (Y × (Z × Z))} (hE : MeasurableSet E)
    {G : Set ((Y × B) × Z)} (hG : MeasurableSet G)
    (hs : ∀ y u z z', ((y,u),z) ∈ G → ((y,u),z') ∈ G → (y,z,z') ∈ E)
    (h : ∀ n, ∀ᵐ w ∂μ, D.state T a n b w ∉ D.live →
      ((v w,D.state T a n b w),g w) ∈ G) :
    Tendsto (fun n ↦ (dispersion μ (fun w ↦ (v w,D.state T a n b w)) g
      (miss (event E))).toReal) atTop (𝓝 0) := by
  have hv := Y₀.observable
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (R.toReal + R.toReal))
  filter_upwards [eventually_gt_atTop 0] with n hn
  let e := (μ.map fun w ↦ ((v w,D.state T a n b w),g w)) Gᶜ
  have hm : Measurable (D.state T a n b) :=
    (D.state_map Y₀.shift Y₀.letter n).comp measurable_prodMk_left
  have he : e ≠ ∞ := measure_ne_top _ _
  have ho : (n : ℝ≥0∞) * e ≤ R :=
    (D.unfinished Y₀.shift Y₀.letter hv hg hG (h n)).trans (hw n)
  have hl := ENNReal.toReal_mono hR ho
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hl
  have hu : dispersion μ (fun w ↦ (v w,D.state T a n b w)) g
      (miss (event E)) ≤ e + e := fail_le hv hm hg hG hE hs
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨he,he⟩) hu).trans ?_
  rw [ENNReal.toReal_add he he]
  exact (le_div_iff₀' (Nat.cast_pos.mpr hn)).mpr (by linarith only [hl])

end Plan

end FlagRecovery.Stopped
end

/-! ### StopAgreement -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost FlagRecovery.Polygon

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace Z] [Nonempty Z]

variable {T : Ω → Ω} {p : Measure A} [IsProbabilityMeasure p]

variable {H : (Y × A) × Z → Z}

namespace Plan

variable (D : Plan A B)


/-- Stopped prediction with a common upper bound for the expected
number of letters read. The event may depend on the visible record.
Only measurability of the terminal certificate and the pointwise
two-sample implication are used. -/
theorem agreement (Y₀ : Record μ v T a)
    (hi : (μ.map fun w ↦ (a w,T w)) = p.prod μ)
    (hg : Measurable g) (hH : Measurable H)
    (he : ∀ᵐ w ∂μ, H ((v (T w),a w),g (T w)) = g w)
    (hd : excess μ v a g ≠ ∞)
    {b : B} {R : ℝ≥0∞} (hR : R ≠ ∞)
    (hw : ∀ n, D.work μ T a n b ≤ R)
    {E : Set (Y × (Z × Z))} (hE : MeasurableSet E)
    {G : Set ((Y × B) × Z)} (hG : MeasurableSet G)
    (hs : ∀ y u z z', ((y,u),z) ∈ G → ((y,u),z') ∈ G → (y,z,z') ∈ E)
    (h : ∀ n, ∀ᵐ w ∂μ, D.state T a n b w ∉ D.live →
      ((v w,D.state T a n b w),g w) ∈ G)
    (k : ℕ) (hk : 0 < k) :
    log k + tariff k / k ≤ (excess μ v a g).toReal * R.toReal +
      tariff k * (dispersion μ v g (event E)).toReal := by
  have hv := Y₀.observable
  let q := dispersion μ v g (event E)
  let I := fun n ↦ excess μ v (D.state T a n b) g
  have hm (n) : Measurable (D.state T a n b) :=
    (D.state_map Y₀.shift Y₀.letter n).comp measurable_prodMk_left
  have hu (n) : I n ≤ excess μ v a g * R :=
    (D.information Y₀ hi hg hH he hd n b).trans (mul_le_mul_right (hw n) _)
  have hf := ENNReal.mul_ne_top hd hR
  have he' := D.residual_zero Y₀ hg hR hw hE hG hs h
  have hp : ∀ n, I n ≠ ∞ := fun n ↦ ne_top_of_le_ne_top hf (hu n)
  have hc : liminf (fun _ : ℕ ↦ q.toReal) atTop = q.toReal :=
    tendsto_const_nhds.liminf_eq
  change _ ≤ _ + _ * q.toReal
  rw [← hc]
  refine lower_limit hp (fun _ ↦ dispersion_le hv (trial_cap E) μ g)
    (fun n ↦ dispersion_le (hv.prodMk (hm n)) (fun _ ↦ tsub_le_self) μ g)
    (fun n ↦ polygon hv (hm n) hg (measurable_event hE) (trial_cap E)) ?_ he' k hk
  intro u hu'
  refine Eventually.of_forall fun n ↦ (ENNReal.toReal_mono hf (hu n)).trans ?_
  rw [ENNReal.toReal_mul]
  exact hu'.le

end Plan

end FlagRecovery.Stopped
end
