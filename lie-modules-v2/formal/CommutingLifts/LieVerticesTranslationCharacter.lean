module
public import CommutingLifts.LieVerticesTranslationParity

/-!
# The sign of an actual normalizing permutation in characteristic p
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Actual Equiv
namespace Flags.Partition.Normal.Grid
variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ}

variable [Fintype X] [DecidableEq X] (s : Supported P X p) (B : Grid P X)
    (K : Type) [Field K] [Fact p.Prime] [CharP K p]

open SemidirectProduct

theorem parity_translations (w : Shifts P) :
    parity K X (B.normalizer s (inl w)).val = 1 := by
  have hw : w ^ p = 1 := by
    funext i
    rw [Pi.pow_apply]
    exact s.2.1 (w i)
  apply parity_trivial K p _ 1
  rw [pow_one,← Subgroup.coe_pow,← map_pow,← map_pow,hw,map_one,map_one,Subgroup.coe_one]

theorem parity_right (d : D P) :
    parity K X (B.normalizer s (inr d)).val =
      parity K P d.1.toEquiv ^ Fintype.card (Index P X) * parity K (Index P X) d.2 := by
  have he : (B.normalizer s (inr d)).val =
      B.e.permCongr (d.1.toEquiv.prodCongr d.2) := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨u,i⟩,rfl⟩ := B.e.surjective x
    rw [normalizer_apply,realize_at,permCongr_apply,B.e.symm_apply_apply]
    exact congrArg (fun h => B.e (h,d.2 i)) (one_mul (d.1 u))
  have gp : IsPGroup p P := fun h => ⟨1,by rw [pow_one,s.2.1]⟩
  obtain ⟨r,h⟩ := IsPGroup.iff_card.mp gp
  rw [he,parity_transport,block_parity,← Nat.card_eq_fintype_card (α := P),h,parity_power K p]

theorem parity_normal (z : Blocks P) :
    parity K X (B.normalizer s z).val =
      parity K P z.right.1.toEquiv ^ Fintype.card (Index P X) *
        parity K (Index P X) z.right.2 := by
  conv_lhs => rw [← inl_left_mul_inr_right z]
  rw [map_mul,Subgroup.coe_mul,map_mul,parity_translations,one_mul,parity_right]

def epsilon (P : Subgroup (Perm X)) : MulAut P →* K :=
  (parity K P).comp (MulAut.toPerm P)

include B in
theorem parity_lift (g : NormGroup P) :
    parity K X g.val =
      epsilon K P (linear s (toWeyl P g)) ^ Fintype.card (Index P X) *
        parity K (Index P X) (onSlots P (toWeyl P g)) := by
  obtain ⟨z,rfl⟩ := (B.normalizer s).surjective g
  rw [parity_normal,linear_mk,slots_mk,normalizer_apply,realize_linear,realize_slots]
  rfl

end Flags.Partition.Normal.Grid

end LieVertices

end
end CommutingLifts
