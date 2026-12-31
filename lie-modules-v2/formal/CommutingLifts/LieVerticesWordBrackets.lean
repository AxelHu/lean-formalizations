module
public import CommutingLifts.LieVerticesTwoNatural
public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Associative words, coefficients and left combs over a commutative ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open MonoidAlgebra Dynkin

variable {A B K : Type} [CommRing K]


abbrev W (K A : Type) [CommRing K] := MonoidAlgebra K (FreeMonoid A)

def letterWord (K : Type) [CommRing K] (v : List A) : W K A := of K _ (FreeMonoid.ofList v)

def atWord (v : List A) : W K A →ₗ[K] K :=
  (FunLike.evalLinearMap K _ (FreeMonoid.ofList v)).comp (coeffLinearEquiv K).toLinearMap

@[simp] theorem at_word (v w : List A) :
    atWord v (letterWord K w) = if w = v then 1 else 0 := by
  change (of K _ (FreeMonoid.ofList w)).coeff (FreeMonoid.ofList v) = _
  rw [of_apply, coeff_single, Finsupp.single_apply]
  simp [eq_comm]

theorem concat (x y : List A) :
    letterWord K x * letterWord K y = letterWord K (x ++ y) := by
  rw [letterWord, letterWord, letterWord, FreeMonoid.ofList_append, map_mul]

def subst (e : A → B) : W K A →ₐ[K] W K B := mapDomainAlgHom K K (FreeMonoid.map e)

@[simp] theorem subst_word (e : A → B) (v : List A) :
    subst e (letterWord K v) = letterWord K (v.map e) := by
  change mapDomain (FreeMonoid.map e) (of K _ (FreeMonoid.ofList v)) = _
  rw [of_apply, mapDomain_single]
  rfl

theorem sub_at {e : A → B} (he : Function.Injective e) (v : List A) (y : W K A) :
    atWord (v.map e) (subst e y) = atWord v y := by
  induction y using MonoidAlgebra.induction_on with
  | of a =>
    change atWord (v.map e) (subst e (letterWord K a.toList)) = atWord v (letterWord K a.toList)
    simp only [subst_word, at_word, (List.map_injective_iff.mpr he).eq_iff]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul t x hx => rw [map_smul, map_smul, map_smul, hx]

def bracket {R : Type} [Ring R] (a b : R) : R := a*b - b*a

theorem skew {R : Type} [Ring R] (a b : R) : bracket a b = -bracket b a := by
  simp [bracket]

theorem jac {R : Type} [Ring R] (a b c : R) :
    bracket a (bracket b c) = bracket (bracket a b) c - bracket (bracket a c) b := by
  simp only [bracket, mul_sub, sub_mul, mul_assoc]
  abel

def grow (x : W K A) (v : List A) : W K A :=
  v.foldl (fun p a => bracket p (letterWord K [a])) x

def comb (K : Type) [CommRing K] : List A → W K A
  | [] => 0
  | a :: x => grow (letterWord K [a]) x

@[simp] theorem grow_cons (p : W K A) (a : A) (x : List A) :
    grow p (a :: x) = grow (bracket p (letterWord K [a])) x := rfl

theorem grow_concat (p : W K A) (x : List A) (a : A) :
    grow p (x ++ [a]) = bracket (grow p x) (letterWord K [a]) := by
  unfold grow
  rw [List.foldl_append]
  rfl

theorem comb_concat {x : List A} (hx : x ≠ []) (a : A) :
    comb K (x ++ [a]) = bracket (comb K x) (letterWord K [a]) := by
  cases x with
  | nil => contradiction
  | cons b v => exact grow_concat _ v a

theorem subst_grow (e : A → B) (p : W K A) (x : List A) :
    subst e (grow p x) = grow (subst e p) (x.map e) := by
  induction x generalizing p with
  | nil => rfl
  | cons a x ih =>
    rw [grow_cons, ih, List.map_cons, grow_cons]
    simp only [bracket, map_sub, map_mul, subst_word, List.map_cons, List.map_nil]

@[simp] theorem subst_comb (e : A → B) (x : List A) :
    subst e (comb K x) = comb K (x.map e) := by
  cases x with
  | nil => exact map_zero _
  | cons a x => simp only [comb, subst_grow, subst_word, List.map_cons, List.map_nil]

end Word

end LieVertices

end
end CommutingLifts
