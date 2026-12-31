module

public import CommutingLifts.LieVerticesYoungPeel

/-!
# The two empty-word coefficients of the coproduct
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module
open scoped Classical TensorProduct

variable {A K : Type} [Field K]

theorem entry_empty_prefix (a : A) (t : Square K A) :
    entry [] [] (delta (X K a) * t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | add _ _ hf hg => rw [mul_add,map_add,hf,hg,add_zero]
  | tmul c d =>
    rw [delta_X,add_mul,map_add,Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,entry_pair,entry_pair,coeff_prefix_nil,
      coeff_prefix_nil,zero_mul,mul_zero,add_zero]

theorem entry_left_prefix (a b : A) (v : List A) (t : Square K A) :
    entry [] (b::v) (delta (X K a) * t) = if a = b then entry [] v t else 0 := by
  induction t using TensorProduct.inductionOn with
  | add _ _ hf hg =>
    rw [mul_add,map_add,hf,hg,map_add]
    split <;> simp
  | tmul c d =>
    rw [delta_X,add_mul,map_add,Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,one_mul,one_mul,entry_pair,entry_pair,
      coeff_prefix_nil,zero_mul,zero_add,coeff_prefix,entry_pair]
    split <;> simp

theorem entry_right_prefix (a b : A) (v : List A) (t : Square K A) :
    entry (b::v) [] (delta (X K a) * t) = if a = b then entry v [] t else 0 := by
  induction t using TensorProduct.inductionOn with
  | add _ _ hf hg =>
    rw [mul_add,map_add,hf,hg,map_add]
    split <;> simp
  | tmul c d =>
    rw [delta_X,add_mul,map_add,Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,one_mul,one_mul,entry_pair,entry_pair,
      coeff_prefix_nil,mul_zero,add_zero,coeff_prefix,entry_pair]
    split <;> simp

theorem left_empty (z : W K A) (v : List A) : entry [] v (delta z) = atWord v z := by
  induction z using on_cons generalizing v with
  | one =>
    rw [map_one (delta (K := K) (A := A)),Algebra.TensorProduct.one_def,entry_pair,
      coeff_one,ite_eq_left rfl,one_mul]
  | cons a u ih =>
    rw [map_mul delta]
    cases v with
    | nil => rw [entry_empty_prefix,coeff_prefix_nil]
    | cons b v => rw [entry_left_prefix,ih,coeff_prefix]
  | add _ _ h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]
  | smul _ _ ih => rw [map_smul,map_smul,map_smul,ih]

theorem right_empty (z : W K A) (v : List A) : entry v [] (delta z) = atWord v z := by
  induction z using on_cons generalizing v with
  | one =>
    rw [map_one (delta (K := K) (A := A)),Algebra.TensorProduct.one_def,entry_pair,
      coeff_one ([] : List A),ite_eq_left rfl,mul_one]
  | cons a u ih =>
    rw [map_mul delta]
    cases v with
    | nil => rw [entry_empty_prefix,coeff_prefix_nil]
    | cons b v => rw [entry_right_prefix,ih,coeff_prefix]
  | add _ _ h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]
  | smul _ _ ih => rw [map_smul,map_smul,map_smul,ih]

end
end CommutingLifts.LieVertices.Young
