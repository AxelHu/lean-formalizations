import FirstPassage
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! The total diameter of the first passages is at most 18 exp(-H).
This bounds Hausdorff content at arbitrarily fine resolutions. -/

noncomputable section
namespace Critical.Cantor.Walk
open MeasureTheory Tree Metric Real Filter Topology
open scoped ENNReal

variable {K : Set Point} {p H : ℝ}

theorem cylinder_size (k : Attractor K) (w : Path) :
    ediam (cyl K w) ≤ ENNReal.ofReal (18*size w) := by
  apply ediam_le
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have le : dist x y ≤ 6 := by
    linarith only [k.bounded x hx,k.bounded y hy,dist_triangle x 0 y,dist_comm (0:Point) y]
  have z := size_pos w
  exact (diameter w x y).trans ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring))

theorem small_at_hit (h : Range p) (a : Passage p H) :
    size a.val ≤ exp (-H)*mass p a.val := by
  have t := a.property.1
  unfold excess at t
  rw [← log_le_log_iff (size_pos _) (mul_pos (exp_pos _) (h.mass_pos _)),
    log_mul (exp_pos _).ne' (h.mass_pos _).ne',log_exp]
  linarith

def budget (H : ℝ) := ENNReal.ofReal (18*exp (-H))

theorem passage_size (k : Attractor K) (h : Range p) (a : Passage p H) :
    ediam (cyl K a.val) ≤ budget H * source k h (cyl K a.val) := by
  refine (cylinder_size k a.val).trans ?_
  rw [← ofReal_measureReal (μ := source k h) (s := cyl K a.val),source_mass,
    budget,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (small_at_hit h a) (by norm_num)

theorem sum_diameters (k : Attractor K) (h : Range p) (H : ℝ) :
    (∑' a : Passage p H, ediam (cyl K a.val)) ≤ budget H := by
  apply le_trans (ENNReal.tsum_le_tsum (passage_size k h))
  rw [ENNReal.tsum_mul_left,← measure_iUnion (apart k p H) (fun _ => measurable_cyl k _)]
  exact mul_le_of_le_one_right' prob_le_one

theorem budget_small : Tendsto budget atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.const_mul 18)
  rw [mul_zero,ENNReal.ofReal_zero] at h
  exact h

theorem cover_cost (k : Attractor K) (h : Range p) {r : ℝ≥0∞} (hr : budget H ≤ r) :
    OuterMeasure.mkMetric'.pre ediam r (ever K p H) ≤ budget H := by
  rw [first_cover k]
  apply (measure_iUnion_le _).trans
  refine le_trans (ENNReal.tsum_le_tsum ?_) (sum_diameters k h H)
  intro a
  apply OuterMeasure.mkMetric'.pre_le
  exact (ENNReal.le_tsum (f := fun a : Passage p H => ediam (cyl K a.val)) a).trans
    ((sum_diameters k h H).trans hr)

theorem length_zero (k : Attractor K) (h : Range p) :
    μH[1] (carrier K p) = 0 := by
  simp only [Measure.hausdorffMeasure,← OuterMeasure.coe_mkMetric,OuterMeasure.mkMetric,
    ENNReal.rpow_one,OuterMeasure.mkMetric',OuterMeasure.iSup_apply]
  apply bot_unique
  refine iSup₂_le fun r pr => ge_of_tendsto budget_small ?_
  filter_upwards [budget_small.eventually_lt_const pr] with H hr
  exact (measure_mono (carrier_high H)).trans (cover_cost k h hr.le)

theorem common_carrier (k : Attractor K) (c : Centered p) :
    MeasurableSet (carrier K p) ∧ carrier K p ⊆ K ∧
    source k c.1 (carrier K p)ᶜ = 0 ∧ μH[1] (carrier K p) = 0 :=
  ⟨carrier_measurable k p,carrier_sub k p,carrier_full k c,length_zero k c.1⟩

end Critical.Cantor.Walk
