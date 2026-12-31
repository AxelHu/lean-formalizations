module
public import CommutingLifts.LieVerticesFreeRename
public import CommutingLifts.LieVerticesWordPivot
public import Mathlib.Data.List.Permutation

/-!
# Actual left-nested brackets with a specified initial generator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Dynkin Word Smith MonoidAlgebra
namespace Multilinear

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

open Young

namespace Anchored
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} {s : List A} {a : A}

abbrev Order (a : A) (s : List A) := {w : List A // (a :: w).Perm s}

def reorder (ha : a ∈ s) :
    Order a s ≃ ↥(s.erase a).permutations.toFinset :=
  let e := List.perm_cons_erase ha
  { toFun := fun v => ⟨v.val,List.mem_toFinset.mpr (List.mem_permutations.mpr
      ((List.perm_cons a).mp (v.property.trans e)))⟩
    invFun := fun v => ⟨v.val,((List.mem_permutations.mp
      (List.mem_toFinset.mp v.property)).cons a).trans e.symm⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem card (ha : a ∈ s) (hd : s.Nodup) : Nat.card (Order a s) = (s.length - 1).factorial := by
  rw [Nat.card_congr (reorder ha),Nat.card_eq_fintype_card,Fintype.card_coe,
    List.toFinset_card_of_nodup (List.nodup_permutations _ (hd.erase _)),
    List.length_permutations,List.length_erase_of_mem ha]

abbrev space (R : Type) [CommRing R] (s : List A) :=
  freePiece R singleWeight (s : Multiset A)

def left (R : Type) [CommRing R] (a : A) (w : List A) :=
  w.foldl (fun u b => ⁅u,FreeLieAlgebra.of R b⁆) (FreeLieAlgebra.of R a)

theorem left_read (R : Type) [CommRing R] (a : A) (w : List A) :
    readFree R _ (left R a w) = comb R (a :: w) := by
  induction w using List.reverseRecOn with
  | nil => exact readFree_letter a
  | append_singleton w b ih =>
    change readFree R _ (left R a (w ++ [b])) = comb R ((a :: w) ++ [b])
    have he : left R a (w ++ [b]) = ⁅left R a w,FreeLieAlgebra.of R b⁆ := by
      rw [left,left,List.foldl_append]; rfl
    rw [he,readFree_lie,ih,readFree_letter,comb_concat (by simp)]

theorem left_generated (R : Type) [CommRing R] (a : A) (w : List A) :
    Generated R singleWeight ((a :: w : List A) : Multiset A) (left R a w) := by
  induction w using List.reverseRecOn with
  | nil => exact .letter a
  | append_singleton w b ih =>
    change Generated R singleWeight (((a :: w) ++ [b] : List A) : Multiset A)
      ((w ++ [b]).foldl _ _)
    rw [← Multiset.coe_add,List.foldl_append]
    exact .lie ih (.letter b)

def basisWord (R : Type) [CommRing R] (v : Order a s) : space R s :=
  ⟨left R a v.val,by
    change Generated R singleWeight _ _
    rw [← Multiset.coe_eq_coe.mpr v.property]
    exact left_generated _ _ _⟩

def read (R : Type) [CommRing R] (s : List A) : space R s →ₗ[R] W R A :=
  (readFree R A).toLinearMap.domRestrict _

theorem column (v : Order a s) :
    read R s (basisWord R v) = comb R (a :: v.val) := left_read _ _ _

theorem dual (hd : s.Nodup) (v w : Order a s) :
    atWord (a :: w.val) (read R s (basisWord R v)) = if v = w then 1 else 0 := by
  have hn := (List.nodup_cons.mp (v.property.symm.nodup hd)).1
  rw [column,comb_first _ _ _ hn]
  simp only [Subtype.val_inj]

end Anchored
end Multilinear

end LieVertices

end
end CommutingLifts
