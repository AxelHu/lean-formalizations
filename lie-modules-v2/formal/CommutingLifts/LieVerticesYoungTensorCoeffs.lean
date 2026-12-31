module

public import CommutingLifts.LieVerticesYoungCoproduct
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The word-pair coefficients separate tensors
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module
open scoped Classical TensorProduct

variable {A K : Type} [CommRing K]

def tensorBasis (K A : Type) [CommRing K] :
    Basis (FreeMonoid A × FreeMonoid A) K (Square K A) :=
  (MonoidAlgebra.basis _ K).tensorProduct (MonoidAlgebra.basis _ K)

def entry (u v : List A) : Square K A →ₗ[K] K :=
  (tensorBasis K A).coord (FreeMonoid.ofList u,FreeMonoid.ofList v)

theorem entry_pair (u v : List A) (a b : W K A) :
    entry u v (a ⊗ₜ[K] b) = atWord u a * atWord v b := by
  rw [entry,Basis.coord_apply,tensorBasis,Basis.tensorProduct_repr_tmul_apply,mul_comm]
  rfl

theorem tensor_ext (a b : Square K A)
    (h : ∀ u v, entry u v a = entry u v b) : a = b := by
  apply (tensorBasis K A).repr.injective
  ext ⟨u,v⟩
  exact h u.toList v.toList

theorem prim_coeffs (a : W K A) :
    a ∈ primitives K A ↔
    ∀ u v, entry u v (delta a) =
      atWord u a * (if [] = v then 1 else 0) + (if [] = u then 1 else 0) * atWord v a := by
  rw [prim_iff]
  constructor
  · intro h u v
    rw [h,map_add,entry_pair,entry_pair,coeff_one,coeff_one]
  intro h
  apply tensor_ext
  intro u v
  rw [h,map_add,entry_pair,entry_pair,coeff_one,coeff_one]

theorem scalar_primitive (r : K)
    (h : r • (1 : W K A) ∈ primitives K A) : r = 0 := by
  have he := (prim_coeffs _).mp h [] []
  rw [map_smul,map_one (delta (K := K) (A := A)),Algebra.TensorProduct.one_def,
    map_smul,entry_pair,map_smul,coeff_one] at he
  simp only [ite_true,mul_one,one_mul,smul_eq_mul] at he
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

theorem power_word (a : A) (m : ℕ) :
    X K a ^ m = letterWord K (List.replicate m a) := by
  induction m with
  | zero => rw [pow_zero,List.replicate_zero,nil_eq_one]
  | succ m ih => rw [pow_succ',ih,List.replicate_succ,cons_eq_mul]

theorem power_at (a : A) (m i : ℕ) :
    atWord (List.replicate i a) (X K a ^ m) = if m = i then 1 else 0 := by
  rw [power_word,at_word]
  have he : List.replicate m a = List.replicate i a ↔ m = i :=
    ⟨fun h => by simpa only [List.length_replicate] using congrArg List.length h,
     fun h => by rw [h]⟩
  simp only [he]

theorem power_ne_zero [Nontrivial K] (a : A) (m : ℕ) : X K a ^ m ≠ 0 := by
  intro h
  have he := power_at (K := K) a m m
  rw [h,map_zero,ite_eq_left rfl] at he
  exact zero_ne_one he

end
end CommutingLifts.LieVertices.Young
