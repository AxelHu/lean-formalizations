module
public import CommutingLifts.LieVerticesFreeAnchorBasis
public import CommutingLifts.LieVerticesMapInduceBaseBasis

/-!
# The integral bracket basis commutes with arbitrary scalar extension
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

open scoped TensorProduct

variable [Finite A]

theorem map_scalar {M : Type} [Monoid M] (φ : R →+* S) (r : R) (x : MonoidAlgebra R M) :
    mapRingHom M φ (r • x) = φ r • mapRingHom M φ x := by
  ext i
  rw [coeff_mapRingHom,coeff_smul,coeff_smul,_root_.smul_apply,_root_.smul_apply,coeff_mapRingHom,smul_eq_mul,
    smul_eq_mul,map_mul]

variable (S : Type) [CommRing S] [Algebra R S]

def extension (ha : a ∈ s) (hd : s.Nodup) :
    S ⊗[R] space R s ≃ₗ[S] space S s :=
  ((basis R ha hd).baseChange S).equiv (basis S ha hd) (Equiv.refl _)

theorem extension_column (ha : a ∈ s) (hd : s.Nodup) (i : Order a s) :
    extension (R := R) S ha hd (1 ⊗ₜ[R] basisWord R i) = basisWord S i := by
  have he := ((basis R ha hd).baseChange S).equiv_apply i (basis S ha hd) (Equiv.refl _)
  simpa only [extension,Basis.baseChange_apply,basis,Basis.mk_apply,Equiv.refl_apply] using he

theorem read_extension (ha : a ∈ s) (hd : s.Nodup) (x : space R s) :
    read S s (extension S ha hd (1 ⊗ₜ[R] x)) =
      mapRingHom _ (algebraMap R S) (read R s x) := by
  have hx : x ∈ Submodule.span R (Set.range (basisWord R (a := a) (s := s))) :=
    spanning R ha Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    rw [extension_column,column,column,comb_map]
  | zero => rw [TensorProduct.tmul_zero,map_zero,map_zero,map_zero,map_zero]
  | add x y _ _ hx hy => rw [TensorProduct.tmul_add,map_add,map_add,hx,hy,map_add,map_add]
  | smul r x _ hx =>
    have he : (1 : S) ⊗ₜ[R] (r • x) = algebraMap R S r • ((1 : S) ⊗ₜ[R] x) := by
      rw [← TensorProduct.smul_tmul,← Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [he,map_smul,map_smul,hx,map_smul,map_scalar]

theorem pure (ha : a ∈ s) (hd : s.Nodup) (r : S) (x : space R s) :
    read S s (extension S ha hd (r ⊗ₜ[R] x)) =
      r • mapRingHom _ (algebraMap R S) (read R s x) := by
  rw [← read_extension S ha hd,← map_smul,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

end Anchored
end Multilinear

end LieVertices

end
end CommutingLifts
