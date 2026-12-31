module
public import CommutingLifts.LieVerticesPredecessor

/-!
# Inserting a new maximum into a partial word
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags.Partition

variable {X K : Type}

namespace Path

open Equiv

variable [LinearOrder X]


open Matrix

variable (K : Type) [Field K]

/-- Missing letters retain their original column in the lower unitriangular matrix. -/
def wordTable (w : List X) : Matrix X X K :=
  of fun i j =>
    if j ∈ w then read K (collapse i) (prev w j) j else if j ≤ i then 1 else 0

def score [Fintype X] (w : List X) : K := (wordTable K w).det

theorem complete [Fintype X] [Nonempty X] (w : List X) (h : ∀ i, i ∈ w) :
    evaluate K (prev w) (standard X K) = score K w := by
  rw [value,score]
  congr 1
  ext i j
  rw [row_stair]
  simp [row,wordTable,h]

theorem reads_small (i : X) {a b : X} (h : a < b) :
    read K (collapse i) a b = if b ≤ i then 1 else 0 := by
  unfold read
  rw [Setoid.ker_def]
  split_ifs <;> first | rfl | grind

theorem reads_large (i : X) {a b : X} (h : a < b) :
    read K (collapse i) b a = if b ≤ i then 1 else 0 := by
  rw [← reads_small K i h]
  simp [read,Setoid.ker_def,eq_comm]

theorem front (a i : X) (w : List X) : wordTable K (a :: w) i a = 1 := by
  simp [wordTable,head,read,Setoid.ker_def]

theorem second (i : X) {x y : X} (w : List X) (h : y < x) :
    wordTable K (x :: y :: w) i y = if x ≤ i then 1 else 0 := by
  simpa [wordTable,prev,seek,h.ne] using reads_large K i h

theorem push_right [Fintype X] (x : X) (l : List X)
    (h : ∀ a ∈ l, a < x) (hl : l ≠ []) : score K (l ++ [x]) = score K l := by
  have hx : x ∉ l := fun ht => (h x ht).false
  have hv := h _ (previous x l [] hx hl)
  unfold score
  congr 1
  ext i j
  by_cases e : j = x
  · subst j
    simpa [wordTable,hx] using reads_small K i hv
  · simp [wordTable,e,prev_snoc e]

theorem push_left [Fintype X] (x b : X) (l : List X) (hx : x ∉ b :: l) (hb : b < x) :
    score K (x :: b :: l) = -score K (b :: l) := by
  have he : wordTable K (x :: b :: l) =
      (wordTable K (b :: l)).submatrix id (swap x b) := by
    ext i j
    rw [submatrix_apply,id_eq]
    by_cases h1 : j = x
    · subst j
      rw [swap_apply_left,front,front]
    by_cases h2 : j = b
    · subst j
      rw [swap_apply_right,second K i l hb]
      simp only [wordTable,of_apply,ite_eq_right hx]
    rw [swap_apply_of_ne_of_ne h1 h2]
    simp [wordTable,h1,tail h1 h2]
  simp [score,he,det_permute',Perm.sign_swap hb.ne']

theorem inside [Fintype X] (x y : X) (l r : List X) (hl : l ≠ [])
    (h : ∀ a ∈ l, a < x) (hy : y < x) (hm : y ∉ l) :
    score K (l ++ x :: y :: r) = 0 := by
  have hx : x ∉ l := fun ht => (h x ht).false
  have hv := h _ (previous x l (y :: r) hx hl)
  have he := after x y l r (by simp [hm,hy.ne])
  apply det_zero_of_column_eq hy.ne'
  intro i
  simp [wordTable,he,reads_small K i hv,reads_large K i hy]

theorem singleton [Fintype X] (a : X) (ha : ∀ b, a ≤ b) : score K [a] = 1 := by
  unfold score
  rw [det_of_isLowerTriangular]
  · exact prod_eq_one fun i _ => by
      by_cases hi : i = a
      · subst i
        exact front K a a []
      · simp [wordTable,hi]
  intro i j h
  change i < j at h
  have hj : j ≠ a := ne_of_gt ((ha i).trans_lt h)
  simp [wordTable,hj,not_le_of_gt h]

end Path
end Flags.Partition

end LieVertices

end
end CommutingLifts
