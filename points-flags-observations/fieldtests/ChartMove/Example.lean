import ChartMove.Neighbor
import ChartMove.Derivative
import ChartMove.Freeze

/-! # An obstruction to a chart bound uniform over all samples -/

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

section Plane

def quarter : Frame 2 where
  val := !![0,1; -1,0]
  inv := !![0,-1; 1,0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_fin_two,Matrix.one_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_fin_two,Matrix.one_apply]

def line (x : ℝ) : Frame 2 where
  val := !![1,0; x,1]
  inv := !![1,0; -x,1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

lemma lower_line (x : ℝ) : CutRecovery.Lower (line x) := by
  constructor
  · intro i j h
    have he : i = 0 := by omega
    have he' : j = 1 := by omega
    subst i j
    rfl
  · intro i j h
    have he : i = 0 := by omega
    have he' : j = 1 := by omega
    subst i j
    rfl
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl

lemma line_box : Box (line (1/2)) := by
  intro i j h
  have he : i = 1 := by omega
  have he' : j = 0 := by omega
  subst i j
  change (1/2:ℝ) ∈ Ico 0 1
  norm_num

lemma quarter_bad : ¬ ∃ L U, Split quarter L U := by
  rintro ⟨L,U,hs⟩
  have he : U = L⁻¹ * quarter := by rw [hs.product,inv_mul_cancel_left]
  have hz := hs.upper 1 0 (by decide)
  rw [he,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two] at hz
  change L.inv 1 0 * 0 + L.inv 1 1 * (-1) = (0:ℝ) at hz
  rw [hs.lower.counit] at hz
  norm_num at hz

end Plane

section Warning

open Matrix

lemma quarter_ok {X : Frame 2} (hx : CutRecovery.Lower X) (hn : X.val 1 0 ≠ 0) :
    ∃ L U, Split (quarter * X) L U := by
  let L := line (-(X.val 1 0)⁻¹)
  refine ⟨L,L⁻¹ * (quarter * X),lower_line _,?_,(mul_inv_cancel_left L _).symm⟩
  intro i j h
  have he : i = 1 := by omega
  have he' : j = 0 := by omega
  subst i j
  rw [Units.val_mul,mul_apply,Fin.sum_univ_two,Units.val_mul,
    mul_apply,Fin.sum_univ_two,mul_apply,Fin.sum_univ_two,hx.unit]
  change -(-(X.val 1 0)⁻¹) * (0*1+1*X.val 1 0) + 1*((-1)*1+0*X.val 1 0) = 0
  simp [hn]

/-- This obstruction works for every positive scale, however small.
The unbounded factors of the quarter turn are essential. -/
theorem no_uniform_anchor (s : Block 2) :
    ∃ X : Frame 2, CutRecovery.Lower X ∧
      (∃ L U, Split (quarter * X) L U) ∧
      ¬ ∃ L U, Split (quarter * anchor s (mesh s X)) L U := by
  let X := turn s (line (1/2))
  have hx : CutRecovery.Lower X := turn_lower _ (lower_line _)
  have hn : X.val 1 0 ≠ 0 := by
    rw [show X = turn s (line (1/2)) from rfl,turn_entry]
    exact mul_ne_zero (root_ne _ _ _) (by change (1/2:ℝ) ≠ 0;norm_num)
  have hm : mesh s X = (1 : Label 2) := by
    rw [FlagTiles.mesh,show X = turn s (line (1/2)) from rfl,scale_turn,criterion (lower_line _)]
    change Box ((1 : Frame 2)⁻¹ * line (1/2))
    simpa only [inv_one,one_mul] using line_box
  have he : anchor s (mesh s X) = 1 := by
    rw [hm]
    change turn s (1 : Frame 2) = 1
    simp [turn]
  refine ⟨X,hx,quarter_ok hx hn,?_⟩
  rw [he,mul_one]
  exact quarter_bad

end Warning

end ChartMove
end
