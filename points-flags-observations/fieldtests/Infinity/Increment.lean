import Typical.Minors
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Exact rank-one increments and their diagonal sum -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Infinity

section Border

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The bordered determinant isolates the entire rank-one increment,
including at a singular matrix. -/
def border (A : Square J) (x : J → ℝ) : Square (J ⊕ Unit) :=
  fromBlocks A (replicateCol Unit (-x)) 0 0

def lastRow (y : J → ℝ) (c : ℝ) : J ⊕ Unit → ℝ :=
  Sum.elim y (fun _ => c)

omit [Fintype J] in
theorem replace (A : Square J) (x y : J → ℝ) (c : ℝ) :
    (border A x).updateRow (Sum.inr ()) (lastRow y c) =
      fromBlocks A (replicateCol Unit (-x)) (replicateRow Unit y) (c • 1) := by
  ext i j
  rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩ <;>
    simp [border,updateRow,lastRow]

theorem increment (A : Square J) (x y : J → ℝ) :
    (A + vecMulVec x y).det - A.det =
      ((border A x).updateRow (Sum.inr ()) (lastRow y 0)).det := by
  have h (u : J → ℝ) : ((border A x).updateRow (Sum.inr ()) (lastRow u 1)).det =
      (A + vecMulVec x u).det := by
    rw [replace,one_smul,det_fromBlocks_one₂₂]
    congr 1
    rw [show replicateCol Unit (-x) * replicateRow Unit u = -vecMulVec x u by
      ext i j
      simp [Matrix.mul_apply,vecMulVec_apply],sub_neg_eq_add]
  have h₀ : lastRow y 1 = lastRow y 0 + lastRow 0 1 := by
    ext i
    cases i <;> simp [lastRow]
  rw [← h,h₀,det_updateRow_add,h]
  simp

theorem inc_add (A : Square J) (x y z : J → ℝ) :
    (A + vecMulVec x (y+z)).det - A.det =
      (A + vecMulVec x y).det - A.det + ((A + vecMulVec x z).det - A.det) := by
  rw [increment,increment,increment,← det_updateRow_add]
  congr 2
  ext i
  cases i <;> simp [lastRow]

theorem inc_scale (A : Square J) (x y : J → ℝ) (b : ℝ) :
    (A + vecMulVec x (b • y)).det - A.det = b * ((A + vecMulVec x y).det - A.det) := by
  rw [increment,increment,← det_updateRow_smul]
  congr 2
  ext i
  cases i <;> simp [lastRow]

theorem inc_left (A : Square J) (x y z : J → ℝ) :
    (A + vecMulVec (x+y) z).det - A.det =
      (A + vecMulVec x z).det - A.det + ((A + vecMulVec y z).det - A.det) := by
  have h (u : J → ℝ) : (A + vecMulVec u z).det = (Aᵀ + vecMulVec z u).det := by
    rw [← det_transpose,transpose_add,transpose_vecMulVec]
  rw [h,h x,h y,← det_transpose A,inc_add]

theorem inc_left_scale (A : Square J) (x y : J → ℝ) (b : ℝ) :
    (A + vecMulVec (b • x) y).det - A.det = b * ((A + vecMulVec x y).det - A.det) := by
  have h (u : J → ℝ) : (A + vecMulVec u y).det = (Aᵀ + vecMulVec y u).det := by
    rw [← det_transpose,transpose_add,transpose_vecMulVec]
  rw [h,h x,← det_transpose A,inc_scale]

end Border

section Jet

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}

/-- The differential of the exterior action on a rank-one input.
The increment is exact even for noninvertible rank-one updates. -/
def jet (n : ℕ) (x y : I → ℝ) : Square (Grade I n) :=
  compound n (1 + vecMulVec x y) - 1

theorem jet_entry (x y : I → ℝ) (s t : Grade I n) :
    jet n x y s t =
      let p := powersetCard.ofFinEmbEquiv.symm s
      let q := powersetCard.ofFinEmbEquiv.symm t
      let A := Matrix.of fun i j => (1 : Square I) (p j) (q i)
      (A + vecMulVec (y ∘ q) (x ∘ p)).det - A.det := by
  rw [jet,Matrix.sub_apply,← compound_one (I := I) n,coefficient,coefficient]
  dsimp only
  congr 2
  ext i j
  simp only [Matrix.add_apply,Matrix.of_apply,Function.comp_apply,vecMulVec_apply,mul_comm]

theorem jet_left_add (n : ℕ) (x y z : I → ℝ) :
    jet n (x+y) z = jet n x z + jet n y z := by
  ext s t
  simp only [Matrix.add_apply,jet_entry]
  exact inc_add _ _ _ _

theorem jet_right_add (n : ℕ) (x y z : I → ℝ) :
    jet n x (y+z) = jet n x y + jet n x z := by
  ext s t
  simp only [Matrix.add_apply,jet_entry]
  exact inc_left _ _ _ _

theorem jet_left_scale (n : ℕ) (x y : I → ℝ) (b : ℝ) :
    jet n (b • x) y = b • jet n x y := by
  ext s t
  simp only [Matrix.smul_apply,smul_eq_mul,jet_entry]
  exact inc_scale _ _ _ _

theorem jet_right_scale (n : ℕ) (x y : I → ℝ) (b : ℝ) :
    jet n x (b • y) = b • jet n x y := by
  ext s t
  simp only [Matrix.smul_apply,smul_eq_mul,jet_entry]
  exact inc_left_scale _ _ _ _

end Jet

section Diagonal

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}

def coord (i : I) : I → ℝ := Pi.single i 1

omit [Fintype I] in
theorem at_coord (i j : I) : coord i j = if j = i then 1 else 0 := by
  simp [coord,Pi.single_apply]

theorem jet_diagonal (x : I → ℝ) (i : I) (s : Grade I n) :
    jet n x (coord i) s s = if i ∈ s.val then x i else 0 := by
  rw [jet_entry]
  let r := powersetCard.ofFinEmbEquiv.symm s
  change (Matrix.of (fun a b => (1 : Square I) (r b) (r a)) +
    vecMulVec (coord i ∘ r) (x ∘ r)).det -
    (Matrix.of fun a b => (1 : Square I) (r b) (r a)).det = _
  have h : (Matrix.of fun a b => (1 : Square I) (r b) (r a)) = (1 : Square (Fin n)) := by
    ext a b
    simp [Matrix.one_apply,r.injective.eq_iff,eq_comm]
  have hv : vecMulVec (coord i ∘ r) (x ∘ r) =
      replicateCol Unit (coord i ∘ r) * replicateRow Unit (x ∘ r) := by
    ext a b
    simp [Matrix.mul_apply,vecMulVec_apply]
  rw [h,hv,det_one_add_replicateCol_mul_replicateRow,Matrix.det_one,add_sub_cancel_left]
  unfold dotProduct
  by_cases hi : i ∈ s.val
  · obtain ⟨j,hj⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
    change r j = i at hj
    subst i
    simp [at_coord,r.injective.eq_iff,hi]
  have hn (j : Fin n) : r j ≠ i := fun he =>
    hi ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mp ⟨j,he⟩)
  simp [at_coord,hn,hi]

theorem axis (n : ℕ) (i : I) :
    jet n (coord i) (coord i) = Matrix.diagonal
      (fun s : Grade I n => if i ∈ s.val then (1:ℝ) else 0) := by
  ext s t
  by_cases h : s = t
  · subst t
    simp [jet_diagonal,at_coord]
  have hp : Preserves t (1 + vecMulVec (coord i) (coord i)) := by
    intro a ha b hb
    have hne : a ≠ b := fun e => ha (e ▸ hb)
    by_cases he : a = i
    · subst i
      simp [vecMulVec_apply,at_coord,hne,hne.symm]
    simp [vecMulVec_apply,at_coord,hne,he]
  rw [jet,Matrix.sub_apply,hp.minor s h]
  simp [h]

theorem euler (n : ℕ) :
    ∑ i : I, jet n (coord i) (coord i) = (n:ℝ) • (1 : Square (Grade I n)) := by
  ext s t
  rw [Matrix.sum_apply,Matrix.smul_apply]
  by_cases h : s = t
  · subst t
    simp only [axis,diagonal_apply_eq,one_apply_eq,smul_eq_mul,mul_one]
    have hc : s.val.card = n := s.property
    simp [Finset.sum_ite_mem,hc]
  simp [axis,h]

theorem full_axis {i : I} (h : n = Fintype.card I) :
    jet n (coord i) (coord i) = 1 := by
  have hu (s : Grade I n) : s.val = Finset.univ :=
    Finset.eq_univ_of_card s.val (s.property.trans h)
  rw [axis]
  ext s t
  simp [Matrix.diagonal_apply,Matrix.one_apply,hu]

end Diagonal

end LocalTest.Masked.Infinity
end
