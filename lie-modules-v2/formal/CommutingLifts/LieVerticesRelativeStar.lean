module
public import CommutingLifts.LieVerticesRelativeConeVertex

/-!
# A signed cone on comparable simplices and the unique missing coefficient
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

namespace Simplicial

variable {P A : Type} [PartialOrder P] [AddCommGroup A] {S T W : Set P}
    {x y z : P} {a b : List P} {n : ℕ} {f g : List P → A}


abbrev Chains (A : Type) [AddCommGroup A] (S : Set P) (n : ℕ) := chain ℤ A (flag S) n

def star (S : Set P) (y : P) (f : List P → A) (a : List P) :=
  if flag S a ∧ y ∈ a then (-1 : ℤ) ^ a.idxOf y • f (a.erase y) else 0

theorem star_mem (hf : f ∈ Chains A S n) (y : P) : star S y f ∈ Chains A S (n+1) := by
  intro a hn
  rw [star] at hn
  split at hn
  · rename_i hh
    have he := (hf (right_ne_zero_of_smul hn)).2
    rw [List.length_erase_of_mem hh.2] at he
    have hp := List.length_pos_of_mem hh.2
    exact ⟨hh.1,by omega⟩
  contradiction

variable [Fintype P]

theorem unique_slot (hf : f ∈ Chains A S n) (hn : y ∉ a)
    (hz : ∀ (j : ℕ) (z : P), z ≠ y → f (a.take j ++ z :: a.drop j) = 0)
    (i : ℕ) (hi : i ≤ a.length) (hi' : flag S (a.take i ++ y :: a.drop i)) :
    deletion f a = (-1 : ℤ) ^ i • f (a.take i ++ y :: a.drop i) := by
  rw [deletion,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))]
  · rw [sum_eq_single_of_mem y (mem_univ _)]
    exact fun z _ h => hz i z h
  intro j hj hne
  have h (z : P) : f (a.take j ++ z :: a.drop j) = 0 := by
    by_cases he : z = y
    · subst z
      by_contra hw
      exact hne (unique_insert hn (Nat.le_of_lt_succ (mem_range.mp hj)) hi (hf hw).1 hi')
    exact hz j z he
  simp [h]

theorem star_at (hf : f ∈ Chains A S n) (hy : y ∈ S) (ha : flag S a) (hn : y ∉ a)
    (hc : ∀ z ∈ a, z ≤ y ∨ y ≤ z) : deletion (star S y f) a = f a := by
  obtain ⟨i,hi,hi'⟩ := ha.extend hy hn hc
  have hz (j : ℕ) (z : P) (he : z ≠ y) : star S y f (a.take j ++ z :: a.drop j) = 0 := by
    unfold star
    apply ite_eq_right
    intro hh
    exact ((insert_mem ..).mp hh.2).elim (Ne.symm he) hn
  rw [unique_slot (star_mem hf _) hn hz i hi hi',star,ite_eq_left ⟨hi',(insert_mem ..).mpr (Or.inl rfl)⟩,
    insert_idx hn i hi,List.erase_eq_eraseIdx_of_idxOf (insert_idx hn i hi),
    erase_insert_word a i hi,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

end Simplicial

end
end CommutingLifts.LieVertices.Relative
