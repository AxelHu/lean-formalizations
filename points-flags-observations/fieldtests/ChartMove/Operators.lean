import ChartMove.Domain

/-! # Analyticity of the operator valued pivot condition -/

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

section Operators

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

abbrev End (d : ℕ) := Mat d →L[ℝ] Mat d

def left (d : ℕ) : Mat d →L[ℝ] End d := LinearMap.toContinuousLinearMap
  { toFun := fun A ↦ LinearMap.toContinuousLinearMap
      { toFun := fun B ↦ A * B
        map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
        map_smul' := fun _ _ ↦ Matrix.mul_smul _ _ _ }
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext
      exact fun C ↦ Matrix.add_mul A B C
    map_smul' := by
      intro r A
      apply ContinuousLinearMap.ext
      exact fun C ↦ Matrix.smul_mul r A C }

def atOne (d : ℕ) : End d →L[ℝ] Mat d := LinearMap.toContinuousLinearMap
  { toFun := fun f ↦ f 1
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

def op (A : Mat d) : End d :=
  1 + (up d).toContinuousLinearMap * left d (A-1)

lemma op_apply (A B : Mat d) : op A B = equation A B := rfl

lemma analytic_op (A : Mat d) : AnalyticAt ℝ op A :=
  analyticAt_const.add (analyticAt_const.mul ((left d).analyticAt _ |>.comp
    (analyticAt_id.sub analyticAt_const)))

lemma analytic_times {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Mat d} {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun x ↦ f x * g x) x := by
  have h := ((left d).analyticAt _ |>.comp hf).mul ((left d).analyticAt _ |>.comp hg)
  have ha := (atOne d).analyticAt _ |>.comp h
  change AnalyticAt ℝ (fun x ↦ f x * (g x * 1)) x at ha
  simpa only [Matrix.mul_one] using ha

theorem open_cell (W : Frame d) :
    (∃ Z P, Split W Z P) ↔ IsUnit (op W.val) :=
  (domain W).trans (ContinuousLinearMap.isUnit_iff_bijective (f := op W.val)).symm

end Operators

end ChartMove
end
