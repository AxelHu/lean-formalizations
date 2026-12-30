module
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The right place action from the labelled regular module by arbitrary substitutions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Place

open MonoidAlgebra Module

abbrev Perms (n : ℕ) := Equiv.Perm (Fin n)
abbrev Regular (K : Type) [Field K] (n : ℕ) := MonoidAlgebra K (Perms n)
abbrev Tensors (K A : Type) [Field K] (n : ℕ) := (Fin n → A) →₀ K

variable {K A B : Type} [Field K] {n : ℕ}

def basisWord (K : Type) [Field K] (w : Fin n → A) : Tensors K A n := Finsupp.single w 1

/-- A permutation lists the slots in the order g(0), ..., g(n-1). -/
def substitute (w : Fin n → A) : Regular K n →ₗ[K] Tensors K A n :=
  (Finsupp.lmapDomain K K (fun g : Perms n => w ∘ g)).comp (coeffLinearEquiv K).toLinearMap

def place (A : Type) (a : Regular K n) : Module.End K (Tensors K A n) :=
  Finsupp.linearCombination K (fun w => substitute w a)

@[simp] theorem sub_perm (w : Fin n → A) (g : Perms n) :
    substitute w (of K _ g) = basisWord K (w ∘ g) := by
  change Finsupp.mapDomain _ (of K _ g).coeff = _
  rw [of_apply, coeff_single, Finsupp.mapDomain_single]
  rfl

theorem on_word (w : Fin n → A) (a : Regular K n) :
    place A a (basisWord K w) = substitute w a := by
  rw [place, basisWord, Finsupp.linearCombination_single, one_smul]

theorem tensor_ext {E : Type} [AddCommGroup E] [Module K E]
    {f h : Tensors K A n →ₗ[K] E}
    (he : ∀ w, f (basisWord K w) = h (basisWord K w)) : f = h := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single w r =>
    have hu : Finsupp.single w r = r • basisWord K w := by
      rw [basisWord, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hu, map_smul, map_smul, he]

theorem sub_left (w : Fin n → A) (g : Perms n) (a : Regular K n) :
    substitute w (of K _ g * a) = substitute (w ∘ g) a := by
  induction a using MonoidAlgebra.induction_on with
  | of h => rw [← map_mul, sub_perm, sub_perm]; rfl
  | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb]
  | smul r a ha => rw [Algebra.mul_smul_comm, map_smul, map_smul, ha]

theorem sub_place (w : Fin n → A) (a b : Regular K n) :
    place A b (substitute w a) = substitute w (a * b) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [sub_perm, on_word, sub_left]
  | add a c ha hc => rw [add_mul, map_add, map_add, map_add, ha, hc]
  | smul r a ha => rw [Algebra.smul_mul_assoc, map_smul, map_smul, map_smul, ha]

theorem place_mul (A : Type) (a b : Regular K n) :
    place A (a * b) = place A b * place A a := by
  apply tensor_ext
  intro w
  rw [mul_apply_eq_comp, on_word, on_word, sub_place]

theorem place_one (K A : Type) [Field K] (n : ℕ) :
    place A (1 : Regular K n) = 1 := by
  apply tensor_ext
  intro w
  rw [on_word, ← map_one (of K (Perms n)), sub_perm]
  rfl

theorem place_idem (A : Type) {e : Regular K n} (he : IsIdempotentElem e) :
    IsIdempotentElem (place A e) := (place_mul A e e).symm.trans (congrArg (place A) he.eq)

theorem sub_injective {w : Fin n → A} (hw : Function.Injective w) :
    Function.Injective (substitute (K := K) w) := by
  have hi : Function.Injective (fun g : Perms n => w ∘ g) :=
    fun _ _ h => Equiv.ext fun i => hw (congrFun h i)
  exact fun _ _ h => MonoidAlgebra.coeff_injective (Finsupp.mapDomain_injective hi h)

def inducedMap (K : Type) [Field K] (f : A → B) : Tensors K A n →ₗ[K] Tensors K B n :=
  Finsupp.lmapDomain K K (fun w => f ∘ w)

theorem natural (a : Regular K n) (f : A → B) :
    (inducedMap K f).comp (place A a) = (place B a).comp (inducedMap K f) := by
  apply tensor_ext
  intro w
  have he {n : ℕ} (t : Fin n → A) : inducedMap K f (basisWord K t) = basisWord K (f ∘ t) := by
    rw [inducedMap, basisWord, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, he, on_word, on_word]
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [sub_perm, sub_perm, he]; rfl
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul r a ha => rw [map_smul, map_smul, map_smul, ha]

def labelledRank (a : Regular K n) := finrank K (LinearMap.mulRight K a).range
def tensorRank (A : Type) (a : Regular K n) := finrank K (place A a).range

theorem lie_inclusion {a e : Regular K n} (he : e ∈ Submodule.span (Regular K n) {a}) :
    (place A e).range ≤ (place A a).range := by
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp he
  change b * a = e at hb
  rw [← hb, place_mul]
  exact LinearMap.range_comp_le_range _ _

end Place

end LieProportions

end
end CommutingLifts
