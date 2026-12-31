module
public import CommutingLifts.LieVerticesSmithAction
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Equivariant maps into the regular module are read at the identity.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module MonoidAlgebra Smith Norms
namespace StableHom

variable {R G M V : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (ρ : Representation R G M)

abbrev maps (σ : Representation R G V) := fixed (ρ.linHom σ)

theorem move {σ : Representation R G V} (a : maps ρ σ) (g : G) (x : M) :
    a.val (ρ g x) = σ g (a.val x) := by
  have e := LinearMap.congr_fun (a.property g) (ρ g x)
  rw [Representation.linHom_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    ← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at e
  exact e.symm

theorem belongs {σ : Representation R G V} (a : M →ₗ[R] V)
    (h : ∀ g x, a (ρ g x) = σ g (a x)) : a ∈ maps ρ σ := by
  intro g
  apply LinearMap.ext
  intro x
  rw [Representation.linHom_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    ← h,← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]

def read : maps ρ (regular R G) →ₗ[R] Dual R M where
  toFun a :=
    { toFun x := (a.val x).coeff 1
      map_add' x y := by rw [map_add,coeff_add,add_apply]
      map_smul' r x := by rw [map_smul,coeff_smul,_root_.smul_apply]; rfl }
  map_add' a b := by
    apply LinearMap.ext
    intro x
    rfl
  map_smul' r a := by
    apply LinearMap.ext
    intro x
    rfl

theorem recover (a : maps ρ (regular R G)) (x : M) (g : G) :
    (a.val x).coeff g = read ρ a (ρ g⁻¹ x) := by
  change _ = (a.val _).coeff 1
  rw [move,regular_coeff,inv_inv,mul_one]

theorem read_injective : Function.Injective (read ρ) := by
  intro a b h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  ext g
  rw [recover,recover,h]

end StableHom

end LieVertices

end
end CommutingLifts
