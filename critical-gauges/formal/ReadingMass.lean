import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith

/-! Comparison of masses at a common scale by counting pairs. A
conditional image measure will be compared with a fixed ambient law.
All balls in the output line are closed. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ENNReal NNReal
namespace Critical.Fine

def mass (ν : Measure ℝ) (y r : ℝ) := ν.real (closedBall y r)

theorem mass_measurable (ν : Measure ℝ) [SFinite ν] (r : ℝ) :
    Measurable (fun y => mass ν y r) := by
  have h : MeasurableSet {z : ℝ × ℝ | dist z.2 z.1 ≤ r} :=
    measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  exact (measurable_measure_prodMk_left (ν := ν) h).ennreal_toReal

def heavy (ν : Measure ℝ) (r a : ℝ) := {y | a < mass ν y r}

theorem heavy_m (ν : Measure ℝ) [SFinite ν] (r a : ℝ) :
    MeasurableSet (heavy ν r a) :=
  measurableSet_lt measurable_const (mass_measurable ν r)

theorem mass_mono (ν : Measure ℝ) [IsFiniteMeasure ν] (y : ℝ) {r t : ℝ}
    (h : r ≤ t) : mass ν y r ≤ mass ν y t :=
  measureReal_mono (closedBall_subset_closedBall h)

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [SFinite ν]
    {A B : Set ℝ} {a b r : ℝ}

/-- Count pairs (x,y) in A × B with distance at most r in two orders.
The second measure may be Lebesgue measure. -/
theorem count_pairs (ma : MeasurableSet A) (mb : MeasurableSet B) (fb : ν B ≠ ∞)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (inside : ∀ x ∈ A, closedBall x r ⊆ B)
    (lower : ∀ x ∈ A, a ≤ mass ν x r) (upper : ∀ x ∈ A, mass μ x (2*r) ≤ b) :
    a * μ.real A ≤ b * ν.real B := by
  let S := {z : ℝ × ℝ | z.1 ∈ A ∧ dist z.2 z.1 ≤ r}
  have hs : MeasurableSet S := (measurable_fst ma).inter
    (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
  have lo : ENNReal.ofReal a * μ A ≤ (μ.prod ν) S := by
    rw [Measure.prod_apply hs,← setLIntegral_const,← lintegral_indicator ma]
    refine lintegral_mono fun x => ?_
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h]
      have e : Prod.mk x ⁻¹' S = closedBall x r := by
        ext y
        exact and_iff_right h
      rw [e]
      exact (ENNReal.ofReal_le_iff_le_toReal
        (ne_top_of_le_ne_top fb (measure_mono (inside x h)))).mpr (lower x h)
    rw [Set.indicator_of_notMem h]
    exact zero_le _
  have hi : (μ.prod ν) S ≤ ENNReal.ofReal b * ν B := by
    rw [Measure.prod_apply_symm hs,← setLIntegral_const,← lintegral_indicator mb]
    refine lintegral_mono fun y => ?_
    let T := (fun x => (x,y)) ⁻¹' S
    by_cases h : T.Nonempty
    · obtain ⟨x,hx⟩ := h
      have xA : x ∈ A := hx.1
      have xy : dist y x ≤ r := hx.2
      rw [Set.indicator_of_mem (inside x xA xy)]
      have sub : T ⊆ closedBall x (2*r) := by
        intro z hz
        have yz : dist y z ≤ r := hz.2
        rw [mem_closedBall]
        linarith only [dist_triangle z y x,dist_comm z y,yz,xy]
      exact (measure_mono sub).trans ((ENNReal.le_ofReal_iff_toReal_le
        (measure_ne_top _ _) hb).mpr (upper x xA))
    change μ T ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]
    exact zero_le _
  have k := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fb) (lo.trans hi)
  simpa only [Measure.real_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb] using k

/-- Most points for the first law avoid heavy balls of the second
law, if their double-radius balls already have small first-law mass. -/
theorem heavy_compare {E : Set ℝ} (mE : MeasurableSet E) (full : ∀ᵐ x ∂μ, x ∈ E)
    (mb : MeasurableSet B) (fb : ν B ≠ ∞)
    (ha : 0 < a) (hb : 0 ≤ b) (inside : ∀ x ∈ E, closedBall x r ⊆ B) :
    μ.real (heavy ν r a) ≤ μ.real (heavy μ (2*r) b) + b * ν.real B / a := by
  let F := heavy ν r a
  let G := heavy μ (2*r) b
  let T := (F ∩ E) \ G
  have mt : MeasurableSet T := ((heavy_m _ _ _).inter mE).diff (heavy_m _ _ _)
  have h : a * μ.real T ≤ b * ν.real B :=
    count_pairs mt mb fb ha.le hb (fun x hx => inside x hx.1.2)
      (fun _ h => le_of_lt h.1.1) (fun _ h => le_of_not_gt h.2)
  have sub : F ≤ᵐ[μ] (G ∪ T : Set ℝ) := full.mono fun x hx xf =>
    or_iff_not_imp_left.mpr fun xg => ⟨⟨xf,hx⟩,xg⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((le_div_iff₀' ha).mpr h)))

end Critical.Fine
end
