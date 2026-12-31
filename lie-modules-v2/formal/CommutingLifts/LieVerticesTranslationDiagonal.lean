module
public import CommutingLifts.LieVerticesTranslationIso

/-!
# Removing the common translation without choosing any individual orbit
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

def diag (_s : Supported P X p) : Subgroup (Shifts P) where
  carrier := {t | ∃ h : P, ∀ i, t i = h}
  one_mem' := ⟨1,fun _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨h,hx⟩ ⟨k,hy⟩
    exact ⟨h*k,fun i => by rw [Pi.mul_apply,hx i,hy i]⟩
  inv_mem' := by
    rintro x ⟨h,hx⟩
    exact ⟨h⁻¹,fun i => by rw [Pi.inv_apply,hx i]⟩

variable (s : Supported P X p)

instance diagNormal : (diag s).Normal := by
  constructor
  rintro t ⟨h,ht⟩ g
  refine ⟨h,fun i => ?_⟩
  rw [Pi.mul_apply,Pi.inv_apply,Pi.mul_apply,ht i,s.1 (g i) h,mul_inv_cancel_right]

theorem turn_diag (d : D P) :
    Subgroup.map (turn P d).toMonoidHom (diag s) = diag s := by
  ext t
  constructor
  · rintro ⟨u,⟨h,hu⟩,rfl⟩
    exact ⟨d.1 h,fun i => by change d.1 (u _) = _; rw [hu]⟩
  · rintro ⟨h,ht⟩
    refine ⟨fun _ => d.1.symm h,⟨d.1.symm h,fun i => rfl⟩,?_⟩
    funext i
    exact (d.1.apply_symm_apply h).trans (ht i).symm

abbrev ModShifts := Shifts P ⧸ diag s

def modTurn : D P →* MulAut (ModShifts s) where
  toFun d := QuotientGroup.congr (diag s) (diag s) (turn P d) (turn_diag s d)
  map_one' := by
    apply MulEquiv.ext
    intro t
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective t
    rfl
  map_mul' := by
    intro d e
    apply MulEquiv.ext
    intro t
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective t
    rfl

theorem modTurn_mk (d : D P) (x : Shifts P) :
    modTurn s d ((QuotientGroup.mk' (diag s)) x) =
      (QuotientGroup.mk' (diag s)) (turn P d x) := rfl

abbrev ModBlocks := SemidirectProduct (ModShifts s) (D P) (modTurn s)

def erase : Blocks P →* ModBlocks s where
  toFun z := ⟨QuotientGroup.mk' (diag s) z.left,z.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem erase_onto : Function.Surjective (erase s) := by
  rintro ⟨x,d⟩
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (diag s) x
  exact ⟨⟨t,d⟩,rfl⟩

theorem erase_one (z : Blocks P) :
    erase s z = 1 ↔ z.left ∈ diag s ∧ z.right = 1 := by
  constructor
  · intro h
    exact ⟨(QuotientGroup.eq_one_iff z.left).mp (congrArg SemidirectProduct.left h),
      congrArg SemidirectProduct.right h⟩
  · rintro ⟨h,e⟩
    exact SemidirectProduct.ext ((QuotientGroup.eq_one_iff z.left).mpr h) e

end Flags.Partition.Normal.Grid

end LieVertices

end
end CommutingLifts
