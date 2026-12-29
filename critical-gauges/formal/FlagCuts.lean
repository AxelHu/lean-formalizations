import Coordinates
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-! One column per pivot, even when a root crosses several flag cuts.
We include the ambient space as the last cut. -/
noncomputable section
open Module Matrix
namespace Critical.Selected
variable {d : ℕ}

structure Cuts (d : ℕ) where
  levels : Finset ℕ
  last : d ∈ levels

namespace Cuts
variable (K : Cuts d)

def next (j : Fin d) := Nat.find (show ∃ k ∈ K.levels, j.val < k from ⟨d,K.last,j.isLt⟩)
theorem chosen (j : Fin d) : K.next j ∈ K.levels ∧ j.val < K.next j :=
  Nat.find_spec (show ∃ k ∈ K.levels, j.val < k from ⟨d,K.last,j.isLt⟩)

theorem first {k : ℕ} (hk : k ∈ K.levels) {j : Fin d} (hj : j.val < k) :
    K.next j ≤ k :=
  Nat.find_min' (show ∃ k ∈ K.levels, j.val < k from ⟨d,K.last,j.isLt⟩) ⟨hk,hj⟩

def roots := Finset.univ.filter (fun r : Fin d × Fin d => K.next r.2 ≤ r.1.val)

theorem crosses (i j : Fin d) :
    (i,j) ∈ K.roots ↔ ∃ k ∈ K.levels, j.val < k ∧ k ≤ i.val := by
  simp only [roots,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h => ⟨_,(K.chosen j).1,(K.chosen j).2,h⟩,by
    rintro ⟨k,hk,a,b⟩
    exact (K.first hk a).trans b⟩

theorem below (r : K.roots) : r.val.2 < r.val.1 :=
  show r.val.2.val < r.val.1.val from lt_of_lt_of_le (K.chosen r.val.2).2 (Finset.mem_filter.mp r.property).2

theorem unipotent (z : K.roots → ℝ) : (chartMatrix K.roots z).det = 1 := by
  have eq (i j : Fin d) (h : i ≤ j) : (i,j) ∉ K.roots :=
    fun a => (not_lt_of_ge h) (K.below ⟨_,a⟩)
  rw [det_of_lowerTriangular]
  · exact Finset.prod_eq_one fun i _ => by simp [chartMatrix,eq i i le_rfl]
  · intro i j lt
    change i < j at lt
    simp [chartMatrix,eq i j lt.le,lt.ne]

end Cuts
end Critical.Selected
