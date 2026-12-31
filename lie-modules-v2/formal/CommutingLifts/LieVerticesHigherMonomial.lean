module

public import CommutingLifts.LieVerticesHigherOrbitCohomology
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Monomial bases and the stabilizer characters
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]
    {X : Type} [MulAction G X]

open MulAction Norms
open TensorProduct

/-- Only the action on a basis and its coefficients are specified. -/
structure Monomial (τ : Rep R G M) (X : Type) [MulAction G X] where
  basis : Basis X R M
  c : G → X → Rˣ
  move : ∀ g x, τ g (basis x) = (c g x : R) • basis (g • x)

namespace Monomial

variable {τ : Rep R G M} (b : Monomial τ X)

theorem scalar_eq (x : X) {r t : R} (h : r • b.basis x = t • b.basis x) :
    r = t := by
  have he := congrArg (b.basis.coord x) h
  simpa [map_smul,Basis.coord_apply,Basis.repr_self_apply] using he

theorem c_one (x : X) : b.c 1 x = 1 := by
  apply Units.ext
  apply b.scalar_eq x
  have h := b.move 1 x
  rw [map_one,one_apply_eq_self,one_smul] at h
  exact h.symm.trans (one_smul _ _).symm

theorem c_mul (g h : G) (x : X) :
    b.c (g*h) x = b.c g (h • x) * b.c h x := by
  apply Units.ext
  apply b.scalar_eq (g • h • x)
  have he := b.move (g*h) x
  rw [map_mul,mul_apply_eq_comp,b.move,map_smul,b.move,mul_smul] at he
  rw [Units.val_mul,mul_comm (b.c g (h • x) : R),mul_smul]
  exact he.symm

def character (x : X) : stabilizer G x →* Rˣ where
  toFun g := b.c g.val x
  map_one' := b.c_one x
  map_mul' g h := by rw [Subgroup.coe_mul,b.c_mul,mem_stabilizer_iff.mp h.property]

variable [Fintype X]

theorem coordinate (g : G) (x : X) (v : M) :
    b.basis.equivFun (τ g v) (g • x) = (b.c g x : R) * b.basis.equivFun v x := by
  let f := (b.basis.coord (g • x)).comp (τ g)
  have he : f = (b.c g x : R) • b.basis.coord x := by
    apply b.basis.ext
    intro y
    unfold f
    rw [LinearMap.comp_apply,b.move,map_smul,
      LinearMap.smul_apply,Basis.coord_apply,Basis.coord_apply,
      Basis.repr_self_apply,Basis.repr_self_apply]
    by_cases h : y = x
    · subst y
      simp
    have hy : g • y ≠ g • x := fun e => h ((MulAction.toPerm g).injective e)
    simp [hy,h]
  exact LinearMap.congr_fun he v

end Monomial

end
end CommutingLifts.LieVertices.Higher
