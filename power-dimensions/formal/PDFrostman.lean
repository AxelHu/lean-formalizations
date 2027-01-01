import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp


/-! # Pointwise growth estimates and Hausdorff dimension -/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal
noncomputable section

namespace ProductRates

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Uniform power bound on all closed balls of radius less than R. -/
def light (μ : Measure X) (s : ℝ≥0) (R : ℝ) : Set X :=
  {x | ∀ r : ℝ, 0 ≤ r → r < R → μ (closedBall x r) ≤ ENNReal.ofReal r ^ (s : ℝ)}

def regular (μ : Measure X) (s : ℝ≥0) : Set X :=
  {x | ∃ R : ℝ, 0 < R ∧ x ∈ light μ s R}

variable {μ : Measure X} {s : ℝ≥0} {R : ℝ} {x : X}

theorem not_light (hx : x ∉ light μ s R) :
    ∃ r : ℝ, 0 ≤ r ∧ r < R ∧ ENNReal.ofReal r ^ (s : ℝ) < μ (closedBall x r) := by
  simp only [light, mem_setOf_eq, not_forall, not_le] at hx
  obtain ⟨r, h₀, h₁, h⟩ := hx
  exact ⟨r, h₀, h₁, h⟩

theorem enlarge_failure {r : ℝ} (hr : r < R)
    (hb : ENNReal.ofReal r ^ (s : ℝ) < μ (closedBall x r)) :
    ∃ t, r < t ∧ t < R ∧ ENNReal.ofReal t ^ (s : ℝ) < μ (closedBall x r) := by
  have cont : Continuous (fun a => ENNReal.ofReal a ^ (s : ℝ)) :=
    ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
  have ev := ((cont.tendsto r).mono_left nhdsWithin_le_nhds
    : Tendsto _ (𝓝[>] r) _).eventually_lt_const hb
  obtain ⟨t, h₁, h₂⟩ := (ev.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hr))).exists
  exact ⟨t, h₂.1, h₂.2, h₁⟩

theorem closed_light (μ : Measure X) (s : ℝ≥0) (R : ℝ) : IsClosed (light μ s R) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  obtain ⟨r, hr0, hr, hb⟩ := not_light hx
  obtain ⟨t, ht, htR, h⟩ := enlarge_failure hr hb
  refine ⟨t-r, sub_pos.mpr ht, ?_⟩
  intro y hy hbad
  have hd := mem_ball.mp hy
  rw [dist_comm] at hd
  have sub : closedBall x r ⊆ closedBall y t :=
    closedBall_subset_closedBall' (by linarith)
  exact (not_le.mpr h) ((measure_mono sub).trans
    (hbad t (hr0.trans ht.le) htR))

theorem regular_iUnion (μ : Measure X) (s : ℝ≥0) :
    regular μ s = ⋃ n : ℕ, light μ s (1 / ((n : ℝ) + 1)) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨R, hR, hx⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hR
    exact ⟨n, fun r hr h => hx r hr (h.trans hn)⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, by positivity, hn⟩

variable [BorelSpace X]

theorem measurable_regular (μ : Measure X) (s : ℝ≥0) :
    MeasurableSet (regular μ s) := by
  rw [regular_iUnion]
  exact MeasurableSet.iUnion fun _ => (closed_light _ _ _).measurableSet

theorem dominated_light (μ : Measure X) (s : ℝ≥0) (hR : 0 < R) :
    μ.restrict (light μ s R) ≤ μH[(s : ℝ)] := by
  apply Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal (R / 2))
    (ENNReal.ofReal_pos.mpr (by positivity))
  intro E hE
  rw [Measure.restrict_apply' (closed_light _ _ _).measurableSet]
  rcases (E ∩ light μ s R).eq_empty_or_nonempty with he | ⟨x, hx, hl⟩
  · simp [he]
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have hd : (ediam E).toReal < R := by
    have := (ENNReal.toReal_le_toReal hf ENNReal.ofReal_ne_top).mpr hE
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  have hsub : E ∩ light μ s R ⊆ closedBall x (ediam E).toReal := by
    intro y hy
    rw [mem_closedBall, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hf, ← edist_dist]
    exact edist_le_ediam_of_mem hy.1 hx
  have b := hl _ ENNReal.toReal_nonneg hd
  rw [ENNReal.ofReal_toReal hf] at b
  exact le_trans (measure_mono hsub) b

end ProductRates
