module
public import CommutingLifts.LieVerticesGreenProjectors
public import CommutingLifts.LieVerticesMoving

/-!
# Coset projectors form an actual equivariant family on the induced factor.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module MulAction
namespace Green
variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    {M : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]

local notation "I" => indSpace K P S
local notation "J" => inducedRep K P S
local notation "B" => Ambient K G M P S

def pick (K S : Type) [Field K] [AddCommGroup S] [Module K S]
    [Module (MonoidAlgebra K P) S] [IsScalarTower K (MonoidAlgebra K P) S]
    (q : G ⧸ P) : End K (indSpace K P S) where
  toFun f := ⟨fun g => if (g : G ⧸ P) = q then f.val g else 0,by
    intro g p
    dsimp only
    rw [QuotientGroup.mk_mul_of_mem g p.property,f.property]
    split <;> simp⟩
  map_add' x y := by
    apply Subtype.ext
    funext g
    change (if (g : G ⧸ P) = q then x.val g + y.val g else 0) =
      (if (g : G ⧸ P) = q then x.val g else 0) + (if (g : G ⧸ P) = q then y.val g else 0)
    split <;> simp
  map_smul' c x := by
    apply Subtype.ext
    funext g
    change (if (g : G ⧸ P) = q then c • x.val g else 0) =
      c • (if (g : G ⧸ P) = q then x.val g else 0)
    split <;> simp

theorem pick_apply (q : G ⧸ P) (f : I) (g : G) :
    (pick K S q f).val g = if (g : G ⧸ P) = q then f.val g else 0 := rfl

theorem pick_shift (q : G ⧸ P) (f : I) (r : G) :
    pick K S (r • q) (shift r f) = shift r (pick K S q f) := by
  apply Subtype.ext
  funext g
  change (if (g : G ⧸ P) = r • q then f.val (r⁻¹ * g) else 0) =
    (if (↑(r⁻¹ * g) : G ⧸ P) = q then f.val (r⁻¹ * g) else 0)
  have eq : ((g : G ⧸ P) = r • q) ↔ (↑(r⁻¹ * g) : G ⧸ P) = q := by
    rw [eq_comm,smul_eq_iff_eq_inv_smul,eq_comm]
    rfl
  simp only [eq]

variable (M)
theorem family (K S : Type) [Field K] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [AddCommGroup S] [Module K S]
    [Module (MonoidAlgebra K P) S] [IsScalarTower K (MonoidAlgebra K P) S] :
    Family G (fun q : G ⧸ P => east M (pick K S q)) := by
  intro g q
  change east M (pick K S (g • q)) =
    act K G _ g * east M (pick K S q) * act K G _ g⁻¹
  have hh : east M (pick K S (g • q)) * (act K G _ g) =
      act K G _ g * east M (pick K S q) := by
    apply LinearMap.ext
    intro v
    symm
    rw [mul_apply_eq_comp,mul_apply_eq_comp,north,east_apply,east_apply,north]
    simp only [map_zero,LinearEquiv.apply_symm_apply,pick_shift]
    rfl
  rw [← hh,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

end Green

end LieVertices

end
end CommutingLifts
