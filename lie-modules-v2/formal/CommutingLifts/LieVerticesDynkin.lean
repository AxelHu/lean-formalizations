module
public import CommutingLifts.LieVerticesTabloids
public import CommutingLifts.LieVerticesFitting
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Perm.Finite

/-!
# The group-algebra Dynkin element and its action on permutation bases
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Dynkin

open Equiv

abbrev Letter (n : ℕ) := ↥(Finset.Icc 1 n)
abbrev Sn (n : ℕ) := Perm (Letter n)
abbrev GroupRing (K : Type*) [Field K] (n : ℕ) := MonoidAlgebra K (Sn n)

variable {n j : ℕ}

def cycleNat (j : ℕ) (hj : 1 ≤ j) : Perm ℕ where
  toFun := turn j
  invFun i := if i = j then 1 else if 1 ≤ i ∧ i < j then i+1 else i
  left_inv i := by simp only [turn]; split_ifs <;> omega
  right_inv i := by simp only [turn]; split_ifs <;> omega

def cycle (n j : ℕ) : Sn n :=
  if h : 1 ≤ j ∧ j ≤ n then
    (cycleNat j h.1).subtypePerm (p := fun i => i ∈ Finset.Icc 1 n) (by
      intro i
      simp only [Finset.mem_Icc]
      change (1 ≤ turn j i ∧ turn j i ≤ n) ↔ _
      unfold turn
      split_ifs <;> omega)
  else 1

theorem cycle_apply (h : 1 ≤ j ∧ j ≤ n) (i : ℕ) :
    Perm.ofSubtype (cycle n j) i = turn j i := by
  by_cases hi : i ∈ Finset.Icc 1 n
  · rw [Perm.ofSubtype_apply_of_mem _ hi, cycle, dite_eq_left h]
    rfl
  · rw [Perm.ofSubtype_apply_of_not_mem _ hi]
    simp only [Finset.mem_Icc] at hi
    unfold turn
    split_ifs <;> omega

def letterSwap (n i j : ℕ) : Sn n :=
  if h : i ∈ Finset.Icc 1 n ∧ j ∈ Finset.Icc 1 n then
    swap ⟨i,h.1⟩ ⟨j,h.2⟩
  else 1

theorem swap_apply (i j : ℕ) (hi : i ∈ Finset.Icc 1 n) (hj : j ∈ Finset.Icc 1 n) :
    Perm.ofSubtype (letterSwap n i j) = swap i j := by
  ext x
  by_cases hx : x ∈ Finset.Icc 1 n
  · rw [Perm.ofSubtype_apply_of_mem _ hx, letterSwap, dite_eq_left ⟨hi,hj⟩]
    simp only [swap_apply_def, Subtype.mk.injEq]
    split_ifs <;> rfl
  · rw [Perm.ofSubtype_apply_of_not_mem _ hx, swap_apply_def,
      ite_eq_right (show x ≠ i from fun h => hx (h ▸ hi)),
      ite_eq_right (show x ≠ j from fun h => hx (h ▸ hj))]

variable (K : Type*) [Field K] {X : Type}

def rep (act : Sn n → X → X) (ho : act 1 = id)
    (hm : ∀ g h, act (g * h) = act g ∘ act h) :
    GroupRing K n →ₐ[K] Module.End K (X →₀ K) :=
  MonoidAlgebra.lift K _ _
    { toFun := fun g => Finsupp.lmapDomain K K (act g)
      map_one' := by
        apply LinearMap.ext
        intro v
        rw [ho, Finsupp.lmapDomain_apply, Finsupp.mapDomain_id]
        rfl
      map_mul' := fun g h => by
        rw [hm, Finsupp.lmapDomain_comp]
        rfl }

abbrev monomial {n : ℕ} (g : Sn n) : GroupRing K n := MonoidAlgebra.of K _ g

def omegaAux (n : ℕ) : ℕ → GroupRing K n
  | 0 => 1
  | m+1 => omegaAux n m * (1 - monomial K (cycle n (m+2)))

def omegaElement (n : ℕ) : GroupRing K n := omegaAux K n (n-1)

variable {K} (ρ : GroupRing K n →ₐ[K] Module.End K (X →₀ K))

theorem represent_word (r : ℕ → X → X)
    (ht : ∀ j, 2 ≤ j → j ≤ n → ∀ v, ρ (monomial K (cycle n j)) v =
      Finsupp.mapDomain (r j) v) (m : ℕ) (hm : m < n) (v : X →₀ K) :
    ρ (omegaAux K n m) v = word r m v := by
  induction m generalizing v with
  | zero => rw [omegaAux, map_one]; rfl
  | succ m ih =>
    rw [omegaAux, mul_sub, mul_one, map_sub, map_mul, LinearMap.sub_apply,
      mul_apply_eq_comp, ht _ (by omega) (by omega), ih (by omega), ih (by omega)]
    rfl

theorem group_ring_regular (K : Type*) [Field K] (n : ℕ) : StablePowers (GroupRing K n) := by
  let : FiniteDimensional K (GroupRing K n) :=
    Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  exact StablePowers.finite_dimension K _

end Dynkin

end LieVertices

end
end CommutingLifts
