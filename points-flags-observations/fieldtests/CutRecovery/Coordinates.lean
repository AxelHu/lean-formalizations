import Infinity.Applications

/-! # Projections and the two rank-one updates -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.CutRecovery


section Projections

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ}

abbrev Frame (n : ℕ) := Atlas.Basis (Fin n)

variable (U : Frame n)

/-- Use the coordinate complement of the first t axes.  Its kernel is
independent of the choice of the unitriangular frame. -/
def proj (t : ℕ) : Square (Fin n) := Matrix.of fun i j ↦
  ∑ a : Fin n, if a.val < t then U.val i a * U.inv a j else 0

lemma proj_zero : proj U 0 = 0 := by ext i j; simp [proj]

lemma proj_full : proj U n = 1 := by
  ext i j
  simp only [proj,of_apply,Fin.isLt,ite_true,← Matrix.mul_apply,U.val_inv]

lemma step (a i j : Fin n) :
    proj U (a.val+1) i j = proj U a.val i j + U.val i a * U.inv a j := by
  unfold proj
  simp only [of_apply]
  have h (s : Fin n) :
      (if s.val < a.val+1 then U.val i s * U.inv s j else 0) =
      (if s.val < a.val then U.val i s * U.inv s j else 0) +
      (if a = s then U.val i a * U.inv a j else 0) := by
    by_cases he : a = s
    · subst s
      simp
    have hne : a.val ≠ s.val := fun h ↦ he (Fin.ext h)
    simp only [if_neg he,add_zero,show s.val < a.val+1 ↔ s.val < a.val by omega]
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]

/-- The inverse is included to make the two triangular actions explicit. -/
structure Lower : Prop where
  left : ∀ i j, i < j → U.val i j = 0
  right : ∀ i j, i < j → U.inv i j = 0
  unit : ∀ i, U.val i i = 1
  counit : ∀ i, U.inv i i = 1

variable {U}

theorem Lower.head (h : Lower U) {t : ℕ} {i : Fin n} (j : Fin n) (hi : i.val < t) :
    proj U t i j = (1 : Square (Fin n)) i j := by
  rw [← U.val_inv,Matrix.mul_apply,proj,of_apply]
  apply Finset.sum_congr rfl
  intro a _
  split
  · rfl
  rw [h.left i a (by omega),zero_mul]

theorem Lower.tail (h : Lower U) {t : ℕ} (i : Fin n) {j : Fin n} (hj : t ≤ j.val) :
    proj U t i j = 0 := by
  rw [proj,of_apply]
  apply Finset.sum_eq_zero
  intro a _
  split
  · rw [h.right a j (by omega),mul_zero]
  rfl

theorem Lower.column (h : Lower U) (a i : Fin n) :
    proj U (a.val+1) i a = U.val i a := by
  rw [step,h.tail i le_rfl,h.counit,zero_add,mul_one]

theorem Lower.row (h : Lower U) (a j : Fin n) :
    (1 : Square (Fin n)) a j - proj U a.val a j = U.inv a j := by
  rw [← h.head j (Nat.lt_succ_self a.val),step,h.unit,one_mul,add_sub_cancel_left]

end Projections

section RankOne

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

/-- k is the last column before the cut and h the first row after it.
The entire normalized direction vanishes outside the cross rectangle. -/
def direction (U : Frame n) (k h : Fin n) : Square (Fin n) :=
  Matrix.of fun i j ↦ U.val i h * U.inv k j

lemma Lower.anchor (H : Lower U) (k h : Fin n) : direction U k h h k = 1 := by
  rw [direction,of_apply,H.unit,H.counit,one_mul]

lemma Lower.advance (H : Lower U) (k h i j : Fin n) :
    proj U (h.val+1) i j = proj U h.val i j +
      direction U k h i k * ((1 : Square (Fin n)) h j - proj U h.val h j) := by
  rw [step,H.row,direction,of_apply,H.counit,mul_one]

lemma Lower.retreat (H : Lower U) (k h i j : Fin n) :
    proj U k.val i j = proj U (k.val+1) i j -
      proj U (k.val+1) i k * direction U k h h j := by
  rw [H.column,direction,of_apply,H.unit,one_mul,step,add_sub_cancel_right]

/-- The pivot of the graph itself is the simple entry. -/
lemma Lower.simple (H : Lower U) (k h : Fin n) (hk : k.val + 1 = h.val) :
    proj U h.val h k = U.val h k := by
  rw [← hk]
  exact H.column _ _

lemma Lower.new_column (H : Lower U) (k h i : Fin n) :
    direction U k h i k = U.val i h := by
  rw [direction,of_apply,H.counit,mul_one]

lemma Lower.new_row (H : Lower U) (k h j : Fin n) :
    direction U k h h j = U.inv k j := by
  rw [direction,of_apply,H.unit,one_mul]

end RankOne

end LocalTest.Masked.CutRecovery
end
