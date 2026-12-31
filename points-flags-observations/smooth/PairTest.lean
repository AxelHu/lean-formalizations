import FiniteCover

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

/-! A measurable relation between two inputs and a random map.
Taking the relation to be membership in a common image ball gives
a genuine sampled ball mass, with its first moment expressed by
the pairwise collision probabilities. -/

structure PairTest (Ω X : Type) [MeasurableSpace Ω] [MeasurableSpace X] where
  event : ℕ → Set ((Ω × X) × X)
  measurable : ∀ m, MeasurableSet (event m)

namespace PairTest
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (P : PairTest Ω X) (η : Measure X) (μ : Measure Ω)
    [IsProbabilityMeasure η] [IsProbabilityMeasure μ]

def ball (m : ℕ) (w : Ω) (x : X) := {y | ((w,x),y) ∈ P.event m}
def mass (m : ℕ) (w : Ω) (x : X) : ℝ := η.real (P.ball m w x)
def collision (m : ℕ) (x y : X) : ℝ := μ.real {w | ((w,x),y) ∈ P.event m}

theorem measurable_mass (m : ℕ) :
    Measurable fun z : Ω × X => P.mass η m z.1 z.2 :=
  (measurable_measure_prodMk_left (ν := η) (P.measurable m)).ennreal_toReal

theorem measurable_at (m : ℕ) (x : X) :
    Measurable fun w => P.mass η m w x :=
  (P.measurable_mass η m).comp (measurable_id.prodMk measurable_const)

theorem integrable_at (m : ℕ) (x : X) :
    Integrable (fun w => P.mass η m w x) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (P.measurable_at η m x).aestronglyMeasurable (Eventually.of_forall ?_)
  intro w
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ P.mass η m w x from measureReal_nonneg)]
  exact measureReal_le_one

theorem first_moment (m : ℕ) (x : X) :
    ∫ w, P.mass η m w x ∂μ = ∫ y, P.collision μ m x y ∂η := by
  let U := {z : Ω × X | ((z.1,x),z.2) ∈ P.event m}
  have hU : MeasurableSet U :=
    (P.measurable m).preimage ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  let F (w : Ω) (y : X) := U.indicator (fun _ => (1 : ℝ)) (w,y)
  have h : Integrable (Function.uncurry F) (μ.prod η) :=
    (integrable_const (1 : ℝ)).indicator hU
  have hw (w : Ω) : ∫ y, F w y ∂η = P.mass η m w x := by
    have hw' : MeasurableSet (P.ball m w x) := hU.preimage measurable_prodMk_left
    exact integral_indicator_one hw'
  have hy (y : X) : ∫ w, F w y ∂μ = P.collision μ m x y := by
    have hy' : MeasurableSet {w | ((w,x),y) ∈ P.event m} :=
      hU.preimage measurable_prodMk_right
    exact integral_indicator_one hy'
  simp_rw [← hw, ← hy]
  exact integral_integral_swap h

theorem integrable_collision (m : ℕ) (x : X) :
    Integrable (P.collision μ m x) η := by
  let U := {z : Ω × X | ((z.1,x),z.2) ∈ P.event m}
  have hU : MeasurableSet U :=
    (P.measurable m).preimage ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hm : Measurable (P.collision μ m x) :=
    (measurable_measure_prodMk_right (μ := μ) hU).ennreal_toReal
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (Eventually.of_forall ?_)
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ P.collision μ m x y from measureReal_nonneg)]
  exact measureReal_le_one

end PairTest
end FlagRecovery.Smooth
