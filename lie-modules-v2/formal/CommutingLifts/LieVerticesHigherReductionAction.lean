module

public import CommutingLifts.LieVerticesHigherPrimary

/-!
# The actual residual representation on the quotient by p
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Residue

variable {G A : Type} [Group G] [AddCommGroup A] (p : ℕ) (ρ : Rep ℤ G A)

@[instance_reducible] def quotientModule (A : Type) [AddCommGroup A] :
    Module (ZMod p) (Reduction (p : ℤ) A) :=
  AddCommGroup.zmodModule (fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    exact killed_reduction _ x)

attribute [local instance] quotientModule

def action : Rep (ZMod p) G (Reduction (p : ℤ) A) where
  toFun g := (reduced (p : ℤ) ρ g).toAddMonoidHom.toZModLinearMap p
  map_one' := LinearMap.ext fun v => LinearMap.congr_fun (map_one (reduced (p : ℤ) ρ)) v
  map_mul' g h := LinearMap.ext fun v =>
    LinearMap.congr_fun (map_mul (reduced (p : ℤ) ρ) g h) v

def invariants : fixedSub (action p ρ) ≃ₗ[ℤ] fixedSub (reduced (p : ℤ) ρ) where
  toFun x := ⟨x.val,(fixed_mem _ _).mpr ((fixed_mem _ _).mp x.property)⟩
  invFun x := ⟨x.val,(fixed_mem _ _).mpr ((fixed_mem _ _).mp x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Residue

end
end CommutingLifts.LieVertices.Higher
