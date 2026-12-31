module
public import CommutingLifts.LieVerticesWordOrbits

/-!
# Reversal on multilinear words and the trace-free middle cut
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open MonoidAlgebra Dynkin

variable {A B K : Type} [Field K] {n m : ℕ}


def rev : W K A →ₗ[K] W K A :=
  mapDomainLinearMap K K (fun x : FreeMonoid A => FreeMonoid.ofList x.toList.reverse)

theorem reverse_word (v : List A) : rev (letterWord K v) = letterWord K v.reverse := by
  change mapDomain (fun x : FreeMonoid A => FreeMonoid.ofList x.toList.reverse) (of K _ (FreeMonoid.ofList v)) = _
  rw [of_apply,mapDomain_single]; rfl

theorem reverse_mul (u v : W K A) : rev (u*v) = rev v * rev u := by
  induction u using MonoidAlgebra.induction_on with
  | of a =>
    induction v using MonoidAlgebra.induction_on with
    | of b =>
      change rev (letterWord K a.toList * letterWord K b.toList) =
        rev (letterWord K b.toList) * rev (letterWord K a.toList)
      rw [concat, reverse_word, reverse_word, reverse_word, List.reverse_append,concat]
    | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,add_mul]
    | smul r x hx => rw [Algebra.mul_smul_comm,map_smul,hx,map_smul,Algebra.smul_mul_assoc]
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,mul_add]
  | smul r x hx => rw [Algebra.smul_mul_assoc,map_smul,hx,map_smul,Algebra.mul_smul_comm]

theorem reverse_at (v : List A) (p : W K A) :
    atWord v.reverse (rev p) = atWord v p := by
  induction p using MonoidAlgebra.induction_on with
  | of a =>
    change atWord v.reverse (rev (letterWord K a.toList)) = atWord v (letterWord K a.toList)
    simp only [reverse_word, at_word, List.reverse_inj]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul r x hx => rw [map_smul,map_smul,map_smul,hx]

variable [CharP K 2]

theorem neg_same (x : W K A) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (Actual.Involution.twice (K := K) x)

theorem reverse_comb (v : List A) : rev (comb K v) = comb K v := by
  induction v using List.reverseRecOn with
  | nil => exact map_zero _
  | append_singleton v a ih =>
    by_cases hv : v = []
    · subst v
      exact (reverse_word (K := K) [a]).trans rfl
    rw [comb_concat hv, bracket, map_sub, reverse_mul, reverse_mul, ih,
        reverse_word, List.reverse_singleton]
    exact (neg_sub _ _).symm.trans (neg_same _)

theorem reverse_lie {n : ℕ} (hn : 1 ≤ n) (v : lie K n) :
    rev (readLie K n v) = readLie K n v := by
  have h : readLie K n v ∈ LinearMap.ker (rev - LinearMap.id) := by
    apply read_induction hn _ v
    intro l _
    exact sub_eq_zero.mpr (reverse_comb l)
  exact sub_eq_zero.mp h

theorem binary (v w : List A) :
    atWord w (comb K v) * atWord w (comb K v) = atWord w (comb K v) := by
  have mul (w : List A) {s t : List A} {u v : W K A} (hu : u ∈ rearrangements K s)
      (hv : v ∈ rearrangements K t)
      (pu : ∀ x, atWord x u * atWord x u = atWord x u)
      (pv : ∀ y, atWord y v * atWord y v = atWord y v) :
      atWord w (u*v) * atWord w (u*v) = atWord w (u*v) := by
    by_cases h : atWord w (u*v) = 0
    · rw [h,zero_mul]
    obtain ⟨x,y,_,_,_,e⟩ := product_support hu hv h
    rw [e,mul_mul_mul_comm,pu,pv]
  have atom (x y : List A) : atWord y (letterWord K x) * atWord y (letterWord K x) =
      atWord y (letterWord K x) := by
    rw [at_word];split <;> simp
  induction v using List.reverseRecOn generalizing w with
  | nil => simp [comb]
  | append_singleton v a ih =>
    by_cases hv : v = []
    · subst v; exact atom [a] _
    rw [comb_concat hv,bracket,map_sub,sub_eq_add_neg,CharTwo.neg_eq,
      add_mul,mul_add,mul_add,mul w (comb_mem v) (mono_mem [a]) ih (atom [a]),
      mul w (mono_mem [a]) (comb_mem v) (atom [a]) ih]
    rw [add_assoc,← add_assoc (_ * _),mul_comm _ (atWord w (comb K v * letterWord K [a])),
      CharTwo.add_self_eq_zero,zero_add]

end Word

end LieVertices

end
end CommutingLifts
