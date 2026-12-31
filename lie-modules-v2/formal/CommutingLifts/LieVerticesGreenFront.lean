module
public import CommutingLifts.LieVerticesGreenGlobal
public import CommutingLifts.LieVerticesBoxLine

/-!
# Place a character line first in a total complex.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction
open scoped TensorProduct
namespace Green

variable {G X Y K : Type} [Group G] [Field K] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [MulAction G X] [MulAction G Y] (a : Box.System G K X)
  (b : Box.System G K Y)

theorem from_bot {n : ℤ} (h : Concentrated a.w a.d n) : a.At ⊥ n := by
  let f : X ≃ fixedPoints (⊥ : Subgroup G) X :=
    { toFun x := ⟨x,fun g => by
        have he : g.val = 1 := g.property
        change g.val • x = x
        rw [he,one_smul]⟩
      invFun := Subtype.val
      left_inv _ := rfl
      right_inv _ := rfl }
  exact Box.relabel f (fun _ _ => rfl) (fun _ => rfl) h

theorem front {n m : ℤ} (ca : a.At ⊥ n) (cb : b.At ⊥ m)
    (ha : finrank K a.H = 1) (χ : G → K) (he : ∀ g x, a.rep g x = χ g • x)
    {Z : Type} [AddCommGroup Z] [Module K Z] (e : b.H ≃ₗ[K] Z) :
    ∃ f : (a.prod b).H ≃ₗ[K] Z, ∀ g : G,
      read (a.prod b).square f (cyclePerm (toPerm g) ((a.prod b).hd g)) =
      χ g • e.conj (b.rep g) := by
  obtain ⟨t,ht⟩ := a.product_action b ca cb
  let l : K ≃ₗ[K] a.H := LinearEquiv.ofFinrankEq K a.H ((finrank_self K).trans ha.symm)
  let u : b.H ≃ₗ[K] (a.prod b).H := (TensorProduct.lid K b.H).symm.trans
    ((TensorProduct.congr l (LinearEquiv.refl K b.H)).trans t)
  have eq (x : b.H) : u x = t (l 1 ⊗ₜ[K] x) := by
    simp only [u,LinearEquiv.trans_apply,TensorProduct.lid_symm_apply,
      TensorProduct.congr_tmul,LinearEquiv.refl_apply]
  let f := u.symm.trans e
  have back (x) : f (u x) = e x :=
    congrArg e (u.symm_apply_apply x)
  refine ⟨f,?_⟩
  intro g
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  have hh : (a.prod b).rep g (u x) = χ g • u (b.rep g x) := by
    rw [eq,eq,ht,he,← TensorProduct.smul_tmul',map_smul]
  have hx : read (a.prod b).square f (cyclePerm (toPerm g) ((a.prod b).hd g)) (f (u x)) =
      f ((a.prod b).rep g (u x)) :=
    read_change (a.prod b).square (LinearEquiv.refl K _) f _ (u x)
  rw [back,hh,map_smul,back] at hx
  rw [hx,LinearMap.smul_apply]
  change _ = χ g • e (b.rep g (e.symm (e x)))
  rw [e.symm_apply_apply]

end Green

end LieVertices

end
end CommutingLifts
