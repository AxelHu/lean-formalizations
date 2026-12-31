import LocalTiles.Variation

/-! # A measurable anchor and a bound in the frame of the prefix -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Coordinate

variable {d : ℕ} {X Y Z P Q F G U V g K : Frame d} {C H B δ : ℝ}
    {s t r u : Block d}

variable {R S W : Frame d} {a : ℝ}
open ChartMove

def toView (M : ChartMove.Mat d) : View d := fun i j ↦ M i j

lemma intoView (d : ℕ) :
    Measurable[borel (ChartMove.Mat d), inferInstance] (toView (d := d)) := by
  letI : MeasurableSpace (ChartMove.Mat d) := borel _
  haveI : BorelSpace (ChartMove.Mat d) := ⟨rfl⟩
  have h : Continuous (toView (d := d)) := by
    unfold toView
    fun_prop
  exact h.measurable

lemma intoMatrix (d : ℕ) :
    Measurable[inferInstance, borel (ChartMove.Mat d)]
      (Matrix.of : View d ≃ ChartMove.Mat d) := by
  letI : MeasurableSpace (ChartMove.Mat d) := borel _
  haveI : BorelSpace (ChartMove.Mat d) := ⟨rfl⟩
  have h : Continuous (Matrix.of : View d ≃ ChartMove.Mat d) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  exact h.measurable

def patch (W : Frame d) := decode (toView (ChartMove.low W.val))

lemma patch_eq (h : Split W Z P) : patch W = Z := by
  rw [patch,h.identify.2]
  exact decode_picture h.lower

/-- The anchor is taken in the physical chart. Its lower factor
in the current frame is used before taking the relative coordinate. -/
def localPoint (g F U : Frame d) (t : Block d) :=
  scale t ((patch (g * anchor t (mesh t F)))⁻¹ * U)

variable {Ω : Type*} [MeasurableSpace Ω] {X₁ F₁ U₁ g₁ : Ω → Frame d}

lemma patch_m (hx : BorelFrame X₁) : BorelFrame fun x ↦ patch (X₁ x) := by
  have h := (intoView d).comp ((ChartMove.low_m d).comp ((intoMatrix d).comp (observe_m hx)))
  exact fun i j ↦ (decode_m d i j).comp h

lemma localPoint_m (t : Block d) (hg : BorelFrame g₁) (hf : BorelFrame F₁)
    (hu : BorelFrame U₁) : BorelFrame fun x ↦ localPoint (g₁ x) (F₁ x) (U₁ x) t := by
  have ha : BorelFrame (fun x ↦ anchor t (report F₁ t x)) :=
    fun i j ↦ (measurable_of_countable (fun z : FlagTiles.Label d ↦
      (anchor t z).val i j)).comp (report_m hf t)
  have h := patch_m (times_m hg ha)
  exact scale_m (fun _ ↦ measurable_const) (times_m h.inverse hu)

end Coordinate

section Radius

variable {d : ℕ} {X Y Z P Q F G U V g K : Frame d} {C H B δ : ℝ}
    {s t r u : Block d}

variable {R S W : Frame d} {a : ℝ}
open ChartMove

def chartBound (d : ℕ) (C : ℝ) := C^2 * (1+d*FlagTiles.size d)

lemma chart_nn (d : ℕ) (C : ℝ) : 0 ≤ chartBound d C := by
  have hs := zero_le_one.trans (size_ge d)
  unfold chartBound
  positivity

lemma diag_bound (hp : Cap P C) (hc : 0 ≤ C) (hf : CutRecovery.Lower F) (t : Block d) :
    ‖(turn (diag P) (part t F)).val‖ ≤ C^2 := by
  apply (small_iff (sq_nonneg _)).mpr
  intro i j
  rw [turn_entry,abs_mul,root,diag_value hp.above,diag_inverse hp.above,abs_mul]
  have hb := mul_le_mul (hp.size i i) (hp.back j j) (abs_nonneg _) hc
  exact (mul_le_of_le_one_right (by positivity) (part_bound hf t i j)).trans
    (hb.trans_eq (pow_two C).symm)

lemma bounded_anchor (hx : Split (g*F) U P) (hp : Cap P C)
    (hf : CutRecovery.Lower F) (hc : 0 ≤ C) (ht : Fading t a)
    (ha : 0 ≤ a) (he : anchorLimit d a C ≤ 1/2) :
    ∃ V Q, Split (g * anchor t (mesh t F)) V Q ∧
      Bound (scale t (V⁻¹ * U)) (chartBound d C) := by
  obtain ⟨V,Q,hv,h⟩ := anchor_exists hf hx hp hc ht ha (he.trans_lt (by norm_num))
  refine ⟨V,Q,hv,(small_iff (chart_nn _ _)).mp ?_⟩
  have hr := (radius_small
    (mul_nonneg (factor_nn _ _) (mul_nonneg ha (sq_nonneg C))) he).2
  have h₀ : 0 ≤ FlagTiles.size d := zero_le_one.trans (size_ge _)
  have hh : ChartMove.allowance d a (FlagTiles.size d) C ≤
      C^2 * (d * FlagTiles.size d) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hr) (sq_nonneg _)
  have hl := (norm_sub_norm_le _ _).trans (h.val.trans hh)
  rw [chartBound]
  linarith only [hl,diag_bound hp hc hf t]

end Radius

end LocalTiles
end
