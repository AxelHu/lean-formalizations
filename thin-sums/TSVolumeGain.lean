import TSSlice

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace ThinSums.Homogeneous

variable {W : Type} [NormedAddCommGroup W]

/-- Unit ball in the coordinates consisting of an auxiliary vector
    and two real coordinates. -/
def ordinary (W : Type) [NormedAddCommGroup W] : Set (W × (ℝ × ℝ)) :=
  {p | p.2 ∈ disc (1 - ‖p.1‖^2)}

def competitor (W : Type) [NormedAddCommGroup W] (a : ℝ) : Set (W × (ℝ × ℝ)) :=
  {p | p.2 ∈ deformedDisc a (1 - ‖p.1‖^2)}

lemma outer_box {w : W} {x y : ℝ} (h : x^2+y^2 ≤ 2*(1-‖w‖^2)) :
    (w,(x,y)) ∈ Metric.closedBall (0:W) 1 ×ˢ
      Icc ((-2,-2) : ℝ × ℝ) (2,2) := by
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [sq_nonneg x, sq_nonneg y]
  · change ((-2:ℝ) ≤ x ∧ (-2:ℝ) ≤ y) ∧ x ≤ 2 ∧ y ≤ 2
    constructor <;> constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg ‖w‖]

lemma compact_competitor [ProperSpace W] (a : ℝ) : IsCompact (competitor W a) := by
  have hr : Continuous (fun p : W × (ℝ × ℝ) => 1 - ‖p.1‖^2) := by fun_prop
  have h1 : Continuous (fun p : W × (ℝ × ℝ) => p.2.1^2+p.2.2^2) := by fun_prop
  have h2 : Continuous (fun p : W × (ℝ × ℝ) => normSq a p.2.1 p.2.2) := by
    unfold normSq first second
    fun_prop
  have hc : IsClosed (competitor W a) :=
    (isClosed_le h1 (hr.const_mul 2)).inter (isClosed_le h2 hr)
  apply ((isCompact_closedBall (0:W) 1).prod
    (isCompact_Icc (a := ((-2,-2) : ℝ × ℝ)) (b := (2,2)))).of_isClosed_subset hc
  rintro ⟨w,x,y⟩ h
  exact outer_box h.1

/-- The slice argument in arbitrary finite dimension. The inequality
    compares actual product volumes; no uniform gain at the rim is needed. -/
theorem volume_gain (W : Type) [NormedAddCommGroup W] [ProperSpace W]
    [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    (μ : Measure W) [SigmaFinite μ] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/1000000) :
    (μ.prod volume) (ordinary W) < (μ.prod volume) (competitor W a) := by
  have hr : Continuous (fun p : W × (ℝ × ℝ) => 1 - ‖p.1‖^2) := by fun_prop
  have h1 : Continuous (fun p : W × (ℝ × ℝ) => p.2.1^2+p.2.2^2) := by fun_prop
  have hm : MeasurableSet (ordinary W) := (isOpen_lt h1 hr).measurableSet
  have hn := (compact_competitor (W := W) a).measurableSet
  have hfin : (μ.prod volume) (ordinary W) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt _ (IsCompact.measure_lt_top (μ := μ.prod (volume : Measure (ℝ × ℝ))) ((isCompact_closedBall (0:W) 1).prod
      (isCompact_Icc (a := ((-2,-2) : ℝ × ℝ)) (b := (2,2)))))
    apply measure_mono
    rintro ⟨w,x,y⟩ hx
    have he : x^2+y^2 < 1 - ‖w‖^2 := hx
    exact outer_box (by nlinarith [sq_nonneg x, sq_nonneg y])
  have hless (w : W) (hw : w ∈ Metric.ball (0:W) 1) :
      volume (Prod.mk w ⁻¹' ordinary W) < volume (Prod.mk w ⁻¹' competitor W a) := by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hz : 0 < 1 - ‖w‖^2 := by nlinarith [norm_nonneg w]
    exact slice_gain ha hb hz (by linarith [sq_nonneg ‖w‖])
  rw [Measure.prod_apply hm] at hfin
  rw [Measure.prod_apply hm, Measure.prod_apply hn]
  apply lintegral_strict_mono_of_ae_le_of_ae_lt_on
    (measurable_measure_prodMk_left hn).aemeasurable hfin _
    (show μ (Metric.ball (0:W) 1) ≠ 0 from
      (Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self (by norm_num)⟩).ne')
    (ae_of_all _ hless)
  refine ae_of_all _ fun w => ?_
  by_cases hw : w ∈ Metric.ball (0:W) 1
  · exact (hless w hw).le
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hw
  apply measure_mono
  rintro ⟨x,y⟩ h
  have hh : x^2+y^2 < 1 - ‖w‖^2 := h
  exfalso
  nlinarith [sq_nonneg x, sq_nonneg y]

end ThinSums.Homogeneous
