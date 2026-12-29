import ProjectionRegular

/-! Explicit exterior-square coordinates in the order 01, 02, 12.
The compound matrix acts on every simple bivector by the stated
exterior power identity. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Projection
open Walk Jets

abbrev End := Point →L[ℝ] Point
abbrev System := Bool → End

def wedge (x y : Point) : Point :=
  ![x 0*y 1-x 1*y 0, x 0*y 2-x 2*y 0, x 1*y 2-x 2*y 1]

def compound (A : End) (x : Point) : Point :=
  x 0 • wedge (A ex) (A ey) + x 1 • wedge (A ex) (A ez) + x 2 • wedge (A ey) (A ez)

theorem compound_wedge (A : End) (x y : Point) :
    compound A (wedge x y) = wedge (A x) (A y) := by
  have d (z : Point) : A z = z 0 • A ex + z 1 • A ey + z 2 • A ez := by
    conv_lhs => rw [expand z,map_add,map_add,map_smul,map_smul,map_smul]
  rw [d x,d y]
  ext i
  fin_cases i <;> simp [compound,wedge] <;> ring

def direct (L : System) : Pair := fun i => L i

def second (L : System) : Pair := fun i => compound (L i)

def GeneralPosition (L : System) := Regular (direct L) ∧ Regular (second L)

theorem diagonal_compound {A : End} {a b c : ℝ}
    (diagonal : ∀ x, A x = diag a b c 1 x) (x : Point) :
    compound A x = diag (a*b) (a*c) (b*c) 1 x := by
  ext i
  fin_cases i <;> simp [compound,wedge,diagonal,diag,ex,ey,ez] <;> ring

theorem general_position {L : System} {a b c : ℝ}
    (simple : Simple (direct L) a b c) (mixed : Mixed (compound (L true))) :
    GeneralPosition L := by
  have d : ∀ x, L false x = diag a b c 1 x := simple.diagonal
  have pb := simple.pos.trans simple.cb
  have pa := pb.trans simple.ba
  have h : Simple (second L) (a*b) (a*c) (b*c) :=
    ⟨mul_lt_mul_of_pos_left simple.cb pa,mul_lt_mul_of_pos_right simple.ba simple.pos,
      mul_pos pb simple.pos,diagonal_compound d,mixed⟩
  exact ⟨simple.regular,h.regular⟩

end Critical.Cantor.Projection
end
