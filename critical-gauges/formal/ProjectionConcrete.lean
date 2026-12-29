import ProjectionExterior
import JetAffine

/-! Verification of the two exterior-power conditions for the actual
matrices. Every one of the nine minors is checked over the rationals. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Projection
open Walk Jets Fibre

def matrices : System := fun i => partLin [i]
def offset (i : Bool) := word [i] 0

theorem left_matrix (x : Point) : matrices false x = diag (3/5) (1/2) (45/101) 1 x := by
  ext i
  fin_cases i <;> norm_num [matrices,partLin_apply,word,branch,left,diag]
  ring

theorem right_matrix (x : Point) :
    matrices true x =
      ![(3/5)*x 0 + 5*drift x, x 1/2 + drift x, (45/101)*x 2 + drift x] := by
  ext i
  fin_cases i <;> norm_num [matrices,partLin_apply,word,branch,right,drift]

theorem all_entries : Mixed (matrices true) := by
  unfold Mixed
  refine ⟨?_,?_,?_⟩
  all_goals
    intro i
    fin_cases i <;> norm_num [right_matrix,ex,ey,ez,drift]

theorem all_minors : Mixed (compound (matrices true)) := by
  unfold Mixed
  refine ⟨?_,?_,?_⟩
  all_goals
    intro i
    fin_cases i <;> norm_num [compound,right_matrix,wedge,ex,ey,ez,drift]

theorem concrete_general : GeneralPosition matrices :=
  general_position (a := 3/5) (b := 1/2) (c := 45/101)
    ⟨by norm_num,by norm_num,by norm_num,left_matrix,all_entries⟩ all_minors

theorem matrices_norm (i : Bool) : ‖matrices i‖ ≤ 61/100 := by
  simpa using word_norm [i]

theorem matrices_invertible (i : Bool) : Function.Bijective (matrices i) :=
  ⟨(linEquiv [i]).injective,lin_onto [i]⟩

end Critical.Cantor.Projection
end
