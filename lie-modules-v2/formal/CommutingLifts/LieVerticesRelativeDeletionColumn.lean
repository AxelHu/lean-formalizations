module
public import CommutingLifts.LieVerticesRelativeDeletion

/-!
# The coefficient boundary agrees with alternating deletion of each simplex
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

variable {P A : Type} [Fintype P] [AddCommGroup A]

def column (a : List P) (r : A) (b : List P) := if b = a then r else 0

omit [Fintype P] in
theorem erase_insert_word (s : List P) (i : ℕ) (hi : i ≤ s.length) (x : P) :
    (s.take i ++ x :: s.drop i).eraseIdx i = s := by
  rw [List.eraseIdx_append_of_length_le (by simp),List.length_take,min_eq_left hi,
    Nat.sub_self,List.eraseIdx_cons_zero,List.take_append_drop]

omit [Fintype P] in
theorem recover_erased (a : List P) (i : ℕ) (hi : i < a.length) :
    (a.eraseIdx i).take i ++ a[i] :: (a.eraseIdx i).drop i = a := by
  have h : (a.take i).length = i := by rw [List.length_take,min_eq_left hi.le]
  have ht := List.take_left (l₁ := a.take i) (l₂ := a.drop (i+1))
  have hd := List.drop_left (l₁ := a.take i) (l₂ := a.drop (i+1))
  rw [h] at ht hd
  rw [List.eraseIdx_eq_take_drop_succ,ht,hd,← List.drop_eq_getElem_cons hi,
    List.take_append_drop]

theorem sum_insert_column (a s : List P) (i : ℕ) (r : A) (hi : i < a.length)
    (hs : i ≤ s.length) :
    ∑ x : P, column a r (s.take i ++ x :: s.drop i) = if a.eraseIdx i = s then r else 0 := by
  by_cases he : a.eraseIdx i = s
  · subst s
    rw [sum_eq_single_of_mem a[i] (mem_univ _),recover_erased a i hi]
    · simp [column]
    · intro x _ hn
      apply ite_eq_right
      intro h
      have hh := (List.cons.inj (List.append_cancel_left
        (h.trans (recover_erased a i hi).symm))).1
      exact hn hh
  rw [ite_eq_right he]
  apply sum_eq_zero
  intro x _
  apply ite_eq_right
  intro h
  apply he
  rw [← h,erase_insert_word s i hs x]

theorem deletion_column (a : List P) (r : A) (s : List P) :
    deletion (column a r) s =
      ∑ i ∈ range a.length, (-1 : ℤ)^i • column (a.eraseIdx i) r s := by
  unfold deletion
  by_cases hl : s.length + 1 = a.length
  · rw [hl]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [sum_insert_column a s i r hi' (by omega)]
    simp only [column,eq_comm]
  have hz (i : ℕ) (x : P) : column a r (s.take i ++ x :: s.drop i) = 0 := by
    apply ite_eq_right
    intro he
    have hh := congrArg List.length he
    rw [List.length_append,List.length_cons,List.length_take,List.length_drop] at hh
    omega
  have hw (i : ℕ) (hi : i ∈ range a.length) :
      (-1 : ℤ)^i • column (a.eraseIdx i) r s = 0 := by
    have he : s ≠ a.eraseIdx i := by
      intro he
      have hh := congrArg List.length he
      rw [List.length_eraseIdx_of_lt (mem_range.mp hi)] at hh
      have := mem_range.mp hi
      omega
    simp [column,he]
  rw [sum_eq_zero hw]
  simp [hz]

end
end CommutingLifts.LieVertices.Relative
