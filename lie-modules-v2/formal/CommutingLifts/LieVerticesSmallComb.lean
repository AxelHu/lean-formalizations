module

public import CommutingLifts.LieVerticesWordOmega

/-!
# Left bracketing as a linear operator on associative words

We include the empty word, so appending a letter introduces a
constant-term correction. On positive-degree inputs, right
multiplication by a Lie comb corresponds to the right adjoint
operator under linear bracketing.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Word MonoidAlgebra

variable {A K : Type} [CommRing K]

/-- Replace each associative word by its left-normed bracket. -/
def bracketWords : W K A →ₗ[K] W K A :=
  (Finsupp.linearCombination K (fun l : FreeMonoid A => comb K l.toList)).comp
    (coeffLinearEquiv K).toLinearMap

theorem bracket_word (l : List A) : bracketWords (letterWord K l) = comb K l := by
  change Finsupp.linearCombination K (fun v : FreeMonoid A => comb K v.toList)
    ((of K _ (FreeMonoid.ofList l)).coeff) = _
  rw [of_apply,coeff_single,Finsupp.linearCombination_single,one_smul]

theorem append_atom (x : W K A) (a : A) :
    bracketWords (x * letterWord K [a]) =
      bracket (bracketWords x) (letterWord K [a]) + atWord [] x • letterWord K [a] := by
  induction x using MonoidAlgebra.induction_on with
  | of l =>
    change bracketWords (letterWord K l.toList * _) =
      bracket (bracketWords (letterWord K l.toList)) _ +
        atWord [] (letterWord K l.toList) • _
    rw [concat,bracket_word,bracket_word,at_word]
    by_cases h : l.toList = []
    · rw [h,ite_eq_left rfl,one_smul,comb,bracket,zero_mul,mul_zero,sub_zero,zero_add]
      rfl
    · rw [comb_concat h,ite_eq_right h,zero_smul,add_zero]
  | add x y hx hy =>
    rw [add_mul,map_add,hx,hy,map_add,map_add,add_smul,add_add_add_comm]
    simp only [bracket,add_mul,mul_add,add_sub_add_comm]
  | smul r x hx =>
    rw [Algebra.smul_mul_assoc,map_smul,hx,map_smul,map_smul,smul_add,
      smul_assoc]
    simp only [bracket,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_sub]

theorem empty_append (x : W K A) (a : A) :
    atWord [] (x * letterWord K [a]) = 0 ∧ atWord [] (letterWord K [a] * x) = 0 := by
  induction x using MonoidAlgebra.induction_on with
  | of l =>
    change atWord [] (letterWord K l.toList * _) = 0 ∧
      atWord [] (_ * letterWord K l.toList) = 0
    simp [concat]
  | add x y hx hy =>
    rw [add_mul,mul_add,map_add,map_add,hx.1,hx.2,hy.1,hy.2,zero_add]
    exact ⟨rfl,rfl⟩
  | smul r x hx =>
    rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,map_smul,map_smul,
      hx.1,hx.2,smul_zero]
    exact ⟨rfl,rfl⟩

theorem empty_comb (l : List A) : atWord [] (comb K l) = 0 := by
  induction l using List.reverseRecOn with
  | nil => rw [comb,map_zero]
  | append_singleton l a _ =>
    by_cases h : l = []
    · rw [h]
      exact (at_word (K := K) [] [a]).trans (ite_eq_right (by simp))
    · rw [comb_concat h,bracket,map_sub,(empty_append (comb K l) a).1,
        (empty_append (comb K l) a).2,sub_zero]

end
end CommutingLifts.LieVertices.Small
