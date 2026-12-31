module

public import CommutingLifts.LieVerticesYoungRetraction

/-!
# A convolution identity splitting off one primitive letter
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module
open scoped Classical TensorProduct

variable {A K : Type} [CommRing K] {x : A}

/-- Projection onto the polynomial algebra in the pivot. -/
def axis (x : A) : W K A →ₐ[K] W K A :=
  insertLetters (fun a => if a = x then X K x else 0)

theorem axis_X (x a : A) :
    axis x (X K a) = if a = x then X K x else 0 := insert_X _ _

theorem axis_prim {u : W K A} (hu : u ∈ primitives K A) :
    axis x u ∈ primitives K A := by
  apply prim_map _ _ hu
  intro a
  rw [axis_X]
  split
  · exact prim_X _
  · exact zero_mem _

def assemble (x : A) : Square K A →ₗ[K] W K A :=
  (TensorProduct.lift (LinearMap.mul K _)).comp
    (TensorProduct.map ((expand x).toLinearMap.comp (compress x)) (axis x).toLinearMap)

theorem assemble_pair (u v : W K A) :
    assemble x (u ⊗ₜ[K] v) = expand x (compress x u) * axis x v := by
  rw [assemble,LinearMap.comp_apply,TensorProduct.map_tmul,TensorProduct.lift.tmul]
  rfl

theorem assemble_letter (a : A) (z : Square K A) :
    assemble x (delta (X K a) * z) = X K a * assemble x z := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => rw [mul_add,map_add,hu,hv,map_add,mul_add]
  | tmul u v =>
    rw [delta_X,add_mul,Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,one_mul,one_mul,map_add,
      assemble_pair,assemble_pair,assemble_pair,map_mul (axis x),axis_X]
    by_cases h : a = x
    · subst a
      rw [ite_eq_left rfl,compress_pivot,expand_raise,bracket,sub_mul,mul_assoc,
        mul_assoc,sub_add_cancel]
    rw [ite_eq_right h,zero_mul,mul_zero,add_zero,compress_other h,map_mul,
      expand_X,adWord,mul_assoc]

/-- The two projections convolve to the identity, without division. -/
theorem assemble_delta (x : A) (u : W K A) : assemble x (delta u) = u := by
  induction u using on_cons with
  | one =>
    rw [map_one (delta (K := K) (A := A)),Algebra.TensorProduct.one_def,
      assemble_pair,compress_one,map_one,map_one,one_mul]
  | cons a u ih => rw [map_mul delta,assemble_letter,ih]
  | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
  | smul _ _ ih => rw [map_smul,map_smul,ih]

theorem prim_split (x : A) {u : W K A} (hu : u ∈ primitives K A) :
    expand x (compress x u) + axis x u = u := by
  have h := assemble_delta x u
  rw [(prim_iff _).mp hu,map_add,assemble_pair,assemble_pair,compress_one,
    map_one,map_one,mul_one,one_mul] at h
  exact h

theorem compress_axis (x : A) {u : W K A} (hu : u ∈ primitives K A) :
    compress x (axis x u) = 0 := by
  have h := congrArg (compress x) (prim_split x hu)
  rw [map_add,compress_expand] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem compress_prim {u : W K A} (hu : u ∈ primitives K A) :
    compress x u ∈ primitives K (Rest x) := by
  apply prim_of_expand
  rw [eq_sub_of_add_eq (prim_split x hu)]
  exact Submodule.sub_mem _ hu (axis_prim hu)

end
end CommutingLifts.LieVertices.Young
