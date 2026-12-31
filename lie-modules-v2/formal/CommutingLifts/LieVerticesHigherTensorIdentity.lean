module

public import CommutingLifts.LieVerticesHigherCommonFactors

/-!
# The character tensor identity in the induction model
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

namespace Shapiro

open Norms

variable {P : Subgroup G} (ρ : Rep R P A) (χ : G →* Rˣ)

/-- The tensor identity for a one-dimensional character. -/
def tensor : induced ρ ≃ₗ[R] induced (twistBy ρ (χ.comp P.subtype)) where
  toFun x := ⟨fun g => (χ g : R) • x.val g,fun h g => by
    dsimp only
    rw [twist_apply,x.property,map_smul,map_mul,Units.val_mul,mul_smul]
    rfl⟩
  invFun y := ⟨fun g => (↑((χ g)⁻¹) : R) • y.val g,fun h g => by
    dsimp only
    rw [y.property,twist_apply,map_smul,map_mul,mul_inv_rev,Units.val_mul,mul_smul]
    change (↑((χ g)⁻¹) : R) • ((↑((χ h.val)⁻¹) : R) •
      ((χ h.val : R) • ρ h (y.val g))) = _
    rw [← mul_smul (↑((χ h.val)⁻¹) : R),← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]⟩
  left_inv x := Subtype.ext (funext fun g => by
    change (↑((χ g)⁻¹) : R) • ((χ g : R) • x.val g) = _
    rw [← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul])
  right_inv y := Subtype.ext (funext fun g => by
    change (χ g : R) • ((↑((χ g)⁻¹) : R) • y.val g) = _
    rw [← mul_smul,← Units.val_mul,mul_inv_cancel,Units.val_one,one_smul])
  map_add' x y := Subtype.ext (funext fun _ => smul_add _ _ _)
  map_smul' r x := Subtype.ext (funext fun _ => smul_comm _ _ _)

theorem tensor_move :
    Equivariant (twistBy (act ρ) χ) (act (twistBy ρ (χ.comp P.subtype)))
      (tensor ρ χ).toLinearMap := by
  intro g x
  rw [twist_apply,map_smul]
  apply Subtype.ext
  funext t
  change (χ g : R) • ((χ t : R) • x.val (t*g)) =
    (χ (t*g) : R) • x.val (t*g)
  rw [map_mul,Units.val_mul,mul_smul,smul_comm]

def twisted (n : ℕ) :
    GroupH (twistBy (act ρ) χ) n ≃ₗ[R]
      GroupH (twistBy ρ (χ.comp P.subtype)) n :=
  (groupIso (tensor ρ χ) (tensor_move ρ χ) n).trans (iso n _)

end Shapiro

end
end CommutingLifts.LieVertices.Higher
