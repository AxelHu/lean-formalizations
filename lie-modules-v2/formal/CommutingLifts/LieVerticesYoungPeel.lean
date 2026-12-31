module

public import CommutingLifts.LieVerticesYoungTensorCoeffs

/-!
# Reading the first letter before and after unshuffling
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module
open scoped Classical TensorProduct

variable {A K : Type} [Field K]

theorem coeff_prefix (a b : A) (v : List A) (z : W K A) :
    atWord (a :: v) (X K b * z) = if b = a then atWord v z else 0 := by
  induction z using on_words with
  | word u =>
    rw [← cons_eq_mul,at_word,at_word]
    by_cases h : b = a <;> simp [h]
  | add u w hu hw =>
    rw [mul_add,map_add,hu,hw,map_add]
    split <;> simp
  | smul r u hu =>
    rw [Algebra.mul_smul_comm,map_smul,hu,map_smul]
    split <;> simp

theorem coeff_prefix_nil (a : A) (z : W K A) : atWord [] (X K a * z) = 0 := by
  induction z using on_words with
  | word u => rw [← cons_eq_mul,at_word,ite_eq_right (by simp)]
  | add u w hu hw => rw [mul_add,map_add,hu,hw,add_zero]
  | smul r u hu => rw [Algebra.mul_smul_comm,map_smul,hu,smul_zero]

def tailAt (a : A) : W K A →ₗ[K] W K A :=
  extend fun v => match v with
    | [] => 0
    | b :: w => if b = a then letterWord K w else 0

theorem tail_one (a : A) : tailAt a (1 : W K A) = 0 := by
  rw [← nil_eq_one,tailAt,extend_word]

theorem tail_prefix (a b : A) (z : W K A) :
    tailAt a (X K b * z) = if b = a then z else 0 := by
  induction z using on_words with
  | word v => rw [← cons_eq_mul,tailAt,extend_word]
  | add u w hu hw =>
    rw [mul_add,map_add,hu,hw]
    split <;> simp
  | smul r u hu =>
    rw [Algebra.mul_smul_comm,map_smul,hu]
    split <;> simp

theorem tail_coeff (a : A) (u : List A) (z : W K A) :
    atWord u (tailAt a z) = atWord (a::u) z := by
  induction z using on_cons with
  | one => rw [tail_one,map_zero,coeff_one,ite_eq_right (by simp)]
  | cons b v _ =>
    rw [tail_prefix,coeff_prefix]
    split
    · rfl
    exact map_zero _
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv]
  | smul _ _ ih => rw [map_smul,map_smul,map_smul,ih]

end
end CommutingLifts.LieVertices.Young
