module
public import CommutingLifts.LieProportionsSplice

/-!
# Embedding the finite tensor powers into an actual free associative algebra
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Place

open MonoidAlgebra

abbrev Words (K A : Type) [Field K] := MonoidAlgebra K (FreeMonoid A)

variable {K A : Type} [Field K] {m n : ℕ}

def monomial (K : Type) [Field K] (v : List A) : Words K A := of K _ (FreeMonoid.ofList v)

def pack : Tensors K A n →ₗ[K] Words K A :=
  (coeffLinearEquiv K).symm.toLinearMap.comp
    (Finsupp.lmapDomain K K (fun w : Fin n → A => FreeMonoid.ofList (List.ofFn w)))

theorem pack_injective : Function.Injective (pack (K := K) (A := A) (n := n)) := by
  have hi : Function.Injective (fun w : Fin n → A => FreeMonoid.ofList (List.ofFn w)) :=
    fun _ _ h => List.ofFn_injective (congrArg FreeMonoid.toList h)
  intro x y he
  exact Finsupp.mapDomain_injective hi ((coeffLinearEquiv K).symm.injective he)

theorem pack_word (w : Fin n → A) :
    pack (basisWord K w) = monomial K (List.ofFn w) := by
  change (coeffLinearEquiv K).symm (Finsupp.mapDomain _ (Finsupp.single w 1)) = _
  rw [Finsupp.mapDomain_single]
  rfl

def put (w : Fin n → A) : Regular K n →ₗ[K] Words K A := pack.comp (substitute w)

theorem put_injective {w : Fin n → A} (hw : Function.Injective w) :
    Function.Injective (put (K := K) w) :=
  pack_injective.comp (sub_injective hw)

theorem put_of (w : Fin n → A) (g : Perms n) :
    put w (of K _ g) = monomial K (List.ofFn (w ∘ g)) := by
  rw [put,LinearMap.comp_apply,sub_perm,pack_word]

theorem put_one (K : Type) [Field K] (w : Fin n → A) :
    put w (1 : Regular K n) = monomial K (List.ofFn w) := by
  rw [← map_one (of K (Perms n)),put_of]
  rfl

theorem put_times (w : Fin n → A) (g : Perms n) (a : Regular K n) :
    put w (of K _ g * a) = put (w ∘ g) a := by
  rw [put, LinearMap.comp_apply, sub_left]
  rfl

theorem monomial_append (K : Type) [Field K] (u v : List A) :
    monomial K (u++v) = monomial K u * monomial K v := by
  rw [monomial,FreeMonoid.ofList_append,map_mul]
  rfl

theorem put_splice (u : Fin m → A) (v : Fin n → A) (a : Regular K m) (b : Regular K n) :
    put (Fin.append u v) (splice a b) = put u a * put v b := by
  induction a, b using splice_linear with
  | base g h =>
    rw [splice_of,put_of,block_append,List.ofFn_fin_append,monomial_append,put_of,put_of]
  | addL a a' b h h' =>
    simp only [splice,map_add,add_mul] at *
    rw [h,h']
  | addR a b b' h h' =>
    simp only [splice,map_add,mul_add] at *
    rw [h,h']
  | smulL r a b h =>
    simp only [splice,map_smul,Algebra.smul_mul_assoc] at *
    rw [h]
  | smulR r a b h =>
    simp only [splice,map_smul,Algebra.mul_smul_comm] at *
    rw [h]

theorem put_flip (u : Fin m → A) (v : Fin n → A) (a : Regular K m) (b : Regular K n) :
    put (Fin.append u v) (splice a b * of K _ (flipBlock m n)) = put v b * put u a := by
  induction a, b using splice_linear with
  | base g h =>
    rw [splice_of, ← map_mul, put_of, put_of, put_of]
    change monomial K (List.ofFn (((Fin.append u v) ∘ block m n (g,h)) ∘ flipBlock m n)) = _
    rw [block_append,flip_list,monomial_append]
  | addL a a' b h h' =>
    simp only [splice,map_add,add_mul,mul_add] at *
    rw [h,h']
  | addR a b b' h h' =>
    simp only [splice,map_add,mul_add,add_mul] at *
    rw [h,h']
  | smulL r a b h =>
    simp only [splice,map_smul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm] at *
    rw [h]
  | smulR r a b h =>
    simp only [splice,map_smul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm] at *
    rw [h]

theorem put_alt (u : Fin m → A) (v : Fin n → A) (a : Regular K m) (b : Regular K n) :
    put (Fin.append u v) (alt a b) = put u a * put v b - put v b * put u a := by
  rw [alt,mul_sub,mul_one,map_sub,put_splice,put_flip]

def space (A : Type) (a : Regular K n) := (pack.comp (place A a)).range

theorem word_in_space (a : Regular K n) (w : Fin n → A) : put w a ∈ space A a :=
  ⟨basisWord K w, by rw [LinearMap.comp_apply,on_word]; rfl⟩

theorem space_induction (a : Regular K n) (S : Submodule K (Words K A))
    (h : ∀ w, put w a ∈ S) : space A a ≤ S := by
  rintro _ ⟨x,rfl⟩
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact S.zero_mem
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  | single w r =>
    have he : Finsupp.single w r = r • basisWord K w := by
      rw [basisWord,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,LinearMap.comp_apply,on_word]
    exact S.smul_mem _ (h w)

theorem space_span (A : Type) (a : Regular K n) :
    space A a = Submodule.span K (Set.range (fun w : Fin n → A => put w a)) := by
  refine le_antisymm (space_induction a _ (fun w => Submodule.subset_span ⟨w,rfl⟩))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨w,rfl⟩
  exact word_in_space a w

end Place

end LieProportions

end
end CommutingLifts
