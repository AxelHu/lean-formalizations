module
public import CommutingLifts.LieVerticesSmithOrbitTrace
public import CommutingLifts.LieVerticesHigherMonomial

/-!
# Normalize a monomial basis so that all coefficients are values of line characters.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module MulAction Smith Higher
namespace AdjustLines

variable {R G M X : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [MulAction G X] {τ : Rep R G M} (b : Monomial τ X)

def toRep (G : Type) [Group G] [MulAction G X] (x : X) : G := (rep_orbit G x).choose

theorem step (x : X) : toRep G x • x = representative G x := (rep_orbit G x).choose_spec

def loop (g : G) (x : X) : stabilizer G (representative G x) :=
  ⟨toRep G (g • x) * g * (toRep G x)⁻¹,mem_stabilizer_iff.mpr (by
    rw [mul_smul,← step (G := G) x,inv_smul_smul,mul_smul,step,rep_step,step])⟩

def unit (x : X) := (b.c (toRep G x) x)⁻¹

theorem coefficient (g : G) (x : X) :
    unit b x * b.c g x =
      b.character (representative G x) (loop g x) * unit b (g • x) := by
  let t := toRep G x
  change (b.c t x)⁻¹ * b.c g x =
    b.c (toRep G (g • x) * g * t⁻¹) (representative G x) * (b.c (toRep G (g • x)) (g • x))⁻¹
  rw [show representative G x = t • x from (step x).symm]
  have h := b.c_mul (toRep G (g • x) * g * t⁻¹) t x
  rw [inv_mul_cancel_right,b.c_mul] at h
  rw [← mul_inv_eq_iff_eq_mul.mpr h]
  let a := b.c (toRep G (g • x)) (g • x)
  rw [mul_assoc a (b.c g x) (b.c t x)⁻¹, mul_comm a (b.c g x * (b.c t x)⁻¹),
    mul_inv_cancel_right, mul_comm]

def normalized : Monomial τ X where
  basis := b.basis.unitsSMul (unit b)
  c g x := b.character (representative G x) (loop g x)
  move g x := by
    rw [Basis.unitsSMul_apply,Basis.unitsSMul_apply]
    change τ g ((unit b x : R) • b.basis x) =
      _ • ((unit b (g • x) : R) • b.basis (g • x))
    rw [map_smul,b.move,smul_smul,smul_smul,← Units.val_mul,← Units.val_mul,coefficient]

end AdjustLines

end LieVertices

end
end CommutingLifts
