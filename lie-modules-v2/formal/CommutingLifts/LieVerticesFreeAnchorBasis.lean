module
public import CommutingLifts.LieVerticesFreeAnchor

/-!
# The fixed-first-letter basis and coefficient functionals on the intrinsic component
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

variable {A : Type} {s : List A} {a : A}
attribute [local instance 100] LieRing.ofAssociativeRing

theorem independent (R : Type) [CommRing R] (a : A) (hd : s.Nodup) :
    LinearIndependent R (basisWord R (a := a) (s := s)) := by
  apply linearIndependent_iff'.mpr
  intro t f hf i hi
  apply_fun fun v : space R s => atWord (a :: i.val) (read R s v) at hf
  simpa [map_sum,dual hd,smul_eq_mul,hi] using hf

theorem as_span (R : Type) [CommRing R] (ha : a ∈ s) :
    LinearMap.range (read R s) = Word.anchor R a s := by
  rw [read,LinearMap.domRestrict,LinearMap.range_comp,Submodule.range_subtype,
    space,readFree_image]
  simp only [Young.ordinary,degree_single,Multiset.coe_eq_coe]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v,hv,rfl⟩
    exact Word.move (straighten ((List.Perm.mem_iff hv).mpr ha)) hv
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v,hv,rfl⟩
  exact Submodule.subset_span ⟨_,hv,rfl⟩

variable [Finite A]

theorem spanning (R : Type) [CommRing R] (ha : a ∈ s) :
    ⊤ ≤ Submodule.span R (Set.range (basisWord R (a := a) (s := s))) := by
  have hi : Function.Injective (read R s) := (readFree_injective R A).comp Subtype.val_injective
  rw [← Submodule.map_le_map_iff_of_injective hi,Submodule.map_top,as_span R ha,
    Submodule.map_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v,hv,rfl⟩
  let i : Order a s := ⟨v,hv⟩
  exact Submodule.subset_span ⟨_,⟨i,rfl⟩,column i⟩

def basis (R : Type) [CommRing R] (ha : a ∈ s) (hd : s.Nodup) :
    Basis (Order a s) R (space R s) :=
  Basis.mk (independent R a hd) (spanning R ha)

theorem basis_val (ha : a ∈ s) (hd : s.Nodup) (v : Order a s) :
    (basis R ha hd v).val = left R a v.val :=
  congrArg Subtype.val (Basis.mk_apply _ _ _)

theorem coordinate (ha : a ∈ s) (hd : s.Nodup) (v : space R s) (i : Order a s) :
    (basis R ha hd).repr v i = atWord (a :: i.val) (read R s v) := by
  let x : space R s →ₗ[R] R :=
    (FunLike.evalLinearMap R _ i).comp (basis R ha hd).repr.toLinearMap
  let y : space R s →ₗ[R] R := (atWord (a :: i.val)).comp (read R s)
  suffices x = y from LinearMap.congr_fun this v
  apply (basis R ha hd).ext
  intro j
  change (basis R ha hd).repr (basis R ha hd j) i =
    atWord (a :: i.val) (read R s (basis R ha hd j))
  rw [(basis R ha hd).repr_self]
  have h : basis R ha hd j = basisWord R j := Basis.mk_apply _ _ _
  rw [h,dual hd,Finsupp.single_apply]
  simp only [show i = j ↔ j = i from eq_comm]

end Anchored
end Multilinear

end LieVertices

end
end CommutingLifts
