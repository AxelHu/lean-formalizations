module
public import CommutingLifts.LieVerticesLiftResult
public import CommutingLifts.LieVerticesLocalSplitDeterminant

/-!
# Lifting a specified isomorphism between actual homologies
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Matrix MulAction Cancellation OrbitRank FlagAction
namespace HomotopyLift

variable {R X G : Type} [CommRing R] [Group G] [Fintype X] [DecidableEq X] [MulAction G X]

namespace Cell
open Smith
attribute [local instance] LocalSplit.residueAlgebra

variable {p : ℕ} [Fact p.Prime] (a : Cell G (Zp p) X)
    {Y : Type} [Fintype Y] [DecidableEq Y] [MulAction G Y]
    [Fintype G] (gp : IsPGroup p G) (b : Cell G (Zp p) Y)
    {s : Subgroup G → ℤ}

include gp in
theorem equiv (h : ∀ P, a.residue.At P (s P) ∧ b.residue.At P (s P))
    (u : H (over (ZMod p) a.d) ≃ₗ[ZMod p] H (over (ZMod p) b.d))
    (hu : u.toLinearMap ∈ MapLift.hom a.special b.special) :
    ∃ z : H a.d ≃ₗ[Zp p] H b.d, z.toLinearMap ∈ MapLift.hom a.rep b.rep ∧
      ∀ x, u (onH (ZMod p) a.d x) = onH (ZMod p) b.d (z x) := by
  obtain ⟨v,hv,ev⟩ := a.lift gp b h u.toLinearMap hu
  have hi : u.symm.toLinearMap ∈ MapLift.hom b.special a.special := by
    intro g x
    apply u.injective
    change u (u.symm (b.special g x)) = u (a.special g (u.symm x))
    rw [u.apply_symm_apply,show u (a.special g (u.symm x)) =
      b.special g (u (u.symm x)) from hu g _,u.apply_symm_apply]
  obtain ⟨w,_,ew⟩ := b.lift gp a (s := s) (fun Q => (h Q).symm) u.symm.toLinearMap hi
  have sur := ZMod.ringHom_surjective (algebraMap (Zp p) (ZMod p))
  let _ := sur.isLocalHom _
  obtain ⟨fa,ma⟩ := a.regular sur (a.residue.at_bot (h ⊥).1)
  obtain ⟨fb,mb⟩ := b.regular sur (b.residue.at_bot (h ⊥).2)
  have rl := LocalSplit.reflect (a.fiber (ZMod p) (h ⊥).1).base (w.comp v)
    (LinearMap.id) (fun x => by
      rw [LinearMap.comp_apply,← ew,← ev]
      exact (u.symm_apply_apply _).symm) Function.bijective_id
  have lr := LocalSplit.reflect (b.fiber (ZMod p) (h ⊥).2).base (v.comp w)
    (LinearMap.id) (fun x => by
      rw [LinearMap.comp_apply,← ev,← ew]
      exact (u.apply_symm_apply _).symm) Function.bijective_id
  have bij : Function.Bijective v :=
    ⟨fun _ _ e => rl.1 (congrArg w e),fun y => by
      obtain ⟨x,hx⟩ := lr.2 y
      exact ⟨w x,hx⟩⟩
  exact ⟨LinearEquiv.ofBijective v bij,hv,ev⟩

end Cell
end HomotopyLift

end LieVertices

end
end CommutingLifts
