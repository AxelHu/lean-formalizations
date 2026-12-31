import ChartMove.Operators

/-! # Analytic factor maps, Borel conventions and compact derivative bounds -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace ChartMove
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles
open scoped Matrix.Norms.Elementwise

section Analytic

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

def inverseUpper (A : Mat d) := atOne d (Ring.inverse (op A))

def low (A : Mat d) := A * inverseUpper A

lemma inverse_solves (h : IsUnit (op A)) : equation A (inverseUpper A) = 1 := by
  change (op A * Ring.inverse (op A)) (1 : Mat d) = _
  rw [Ring.mul_inverse_cancel _ h,ContinuousLinearMap.one_apply]

lemma Split.identify (h : Split W Z P) :
    inverseUpper W.val = P.inv ∧ low W.val = Z.val := by
  have hb := (domain W).mp ⟨Z,P,h⟩
  have he : inverseUpper W.val = P.inv :=
    hb.1 ((inverse_solves ((open_cell W).mp ⟨Z,P,h⟩)).trans h.solution.symm)
  refine ⟨he,?_⟩
  rw [low,he,h.product,Units.val_mul,Matrix.mul_assoc,P.val_inv,Matrix.mul_one]

lemma analytic_inverseUpper (h : IsUnit (op A)) : AnalyticAt ℝ inverseUpper A := by
  have hu : AnalyticAt ℝ Ring.inverse (op A) := analyticAt_inverse h.unit
  exact ((atOne d).analyticAt _).comp (hu.comp (analytic_op A))

theorem analytic_low (h : IsUnit (op A)) : AnalyticAt ℝ low A :=
  analytic_times analyticAt_id (analytic_inverseUpper h)

theorem analytic_at_split (h : Split W Z P) :
    low W.val = Z.val ∧ inverseUpper W.val = P.inv ∧
    AnalyticAt ℝ low W.val ∧ AnalyticAt ℝ inverseUpper W.val := by
  have e := (open_cell W).mp ⟨Z,P,h⟩
  exact ⟨h.identify.2,h.identify.1,analytic_low e,analytic_inverseUpper e⟩

end Analytic

section Regular

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

def cell (d : ℕ) : Set (Mat d) := {A | IsUnit (op A)}

theorem cell_open (d : ℕ) : IsOpen (cell d) :=
  Units.isOpen.preimage (continuous_iff_continuousAt.mpr fun A ↦ (analytic_op A).continuousAt)

theorem admits (h : A ∈ cell d) : ∃ W Z P : Frame d, W.val = A ∧ Split W Z P := by
  obtain ⟨_,hl⟩ := solution (inverse_solves h)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (unit_lower hl)
  rw [Matrix.det_mul] at hd
  obtain ⟨W,rfl⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_of_mul_isUnit_left hd)
  obtain ⟨Z,P,hp⟩ := (open_cell W).mpr h
  exact ⟨W,Z,P,rfl,hp⟩

theorem outside (h : A ∉ cell d) : low A = 0 := by
  have hn : ¬IsUnit (op A) := h
  rw [low,inverseUpper,Ring.inverse_non_unit _ hn,map_zero,Matrix.mul_zero]

theorem low_m (d : ℕ) : Measurable[borel (Mat d), borel (Mat d)] (low (d := d)) := by
  letI : MeasurableSpace (Mat d) := borel (Mat d)
  haveI : BorelSpace (Mat d) := ⟨rfl⟩
  have he : low = (cell d).piecewise low (fun _ ↦ 0) := by
    funext A
    by_cases h : A ∈ cell d
    · exact (Set.piecewise_eq_of_mem _ _ _ h).symm
    · simp only [Set.piecewise_eq_of_notMem _ _ _ h,outside h]
  have hc : ContinuousOn low (cell d) :=
    fun _ h ↦ (analytic_low h).continuousAt.continuousWithinAt
  rw [he]
  exact hc.measurable_piecewise continuousOn_const (cell_open _).measurableSet

theorem derivatives {K : Set (Mat d)} (hk : IsCompact K) (h : K ⊆ cell d) :
    ∃ C : ℝ, ∀ A ∈ K, ‖fderiv ℝ low A‖ ≤ C := by
  apply hk.exists_bound_of_continuousOn
  exact fun _ ha ↦ (analytic_low (h ha)).fderiv.continuousAt.continuousWithinAt

end Regular

end ChartMove
end
