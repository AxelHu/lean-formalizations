module
public import CommutingLifts.LieVerticesTranslationQuotient

/-!
# The affine action on the sections of the orbit partition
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

variable (s : Supported P X p) (B : Grid P X)

theorem normalizer_right (d : D P) :
    B.normalizer s ⟨1,d⟩ = B.ι (B.l d) := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨⟨u,i⟩,rfl⟩ := B.e.surjective x
  rw [normalizer_apply,realize_at,B.ι_l,at_lift]
  exact congrArg (fun h => B.e (h,d.2 i)) (one_mul (d.1 u))

theorem weylBlocks_inc (d : D P) :
    B.weylBlocks s (B.inc d) = ⟨1,d⟩ := by
  rw [inc_def,← normalizer_right s,B.weylBlocks_apply]
  rfl

theorem read_right (w : Weyl P) :
    (B.weylBlocks s w).right = (linear s w,onSlots P w) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective w
  obtain ⟨z,rfl⟩ := (B.normalizer s).surjective g
  change (B.weylBlocks s (toWeyl P (B.normalizer s z))).right = _
  rw [B.weylBlocks_apply]
  change z.right = (P.normalizerMonoidHom (B.realizeBlock s z),slots P X (B.realizeBlock s z))
  rw [realize_linear,realize_slots]

def displacement (t : ModShifts s) : Sections P X :=
  onSections P ((B.weylBlocks s).symm ⟨t,1⟩) B.slice

theorem displace (w : Weyl P) :
    B.displacement s (B.weylBlocks s w).left = onSections P w B.slice := by
  have h : (B.weylBlocks s).symm ⟨(B.weylBlocks s w).left,1⟩ *
      B.inc (B.weylBlocks s w).right = w := by
    apply (B.weylBlocks s).injective
    rw [map_mul,MulEquiv.apply_symm_apply,weylBlocks_inc]
    exact SemidirectProduct.inl_left_mul_inr_right _
  rw [displacement,← B.sections_inc (B.weylBlocks s w).right,← Perm.mul_apply,← map_mul,h]
  rw [B.sections_inc]

variable (a : X)
include a in
theorem invariant_displacements : Function.Bijective (B.displacement s) := by
  constructor
  · intro t u h
    have stable (v : ModShifts s) :
        B.triple s ((B.weylBlocks s).symm ⟨v,1⟩) = (B.displacement s v,1) := by
      unfold triple
      rw [← B.read_right,MulEquiv.apply_symm_apply]
      rfl
    have e := B.injective s a ((stable t).trans
      ((congrArg (fun y => (y,(1 : D P))) h).trans (stable u).symm))
    exact congrArg SemidirectProduct.left ((B.weylBlocks s).symm.injective e)
  · intro y
    obtain ⟨w,hw,_,_⟩ := B.realizes s a y 1 1
    exact ⟨_,(B.displace s w).trans hw⟩

def affineSections (a : X) : ModShifts s ≃ Sections P X :=
  Equiv.ofBijective _ (B.invariant_displacements s a)

theorem affine_move (w : Weyl P) (t : ModShifts s) :
    onSections P w (B.affineSections s a t) =
      B.affineSections s a ((B.weylBlocks s w).left * modTurn s (B.weylBlocks s w).right t) := by
  have e := B.displace s (w * (B.weylBlocks s).symm ⟨t,1⟩)
  rw [map_mul,MulEquiv.apply_symm_apply,map_mul,Perm.mul_apply] at e
  exact e.symm

end Flags.Partition.Normal.Grid

end LieVertices

end
end CommutingLifts
