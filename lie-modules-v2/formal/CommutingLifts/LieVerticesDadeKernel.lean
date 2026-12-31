module
public import CommutingLifts.LieVerticesDadeFixed

/-!
# The actual augmentation submodule of functions on a finite set
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
open Box.System
namespace Dade

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [Field K]

def omega (K X : Type) [Field K] [Fintype X] : Submodule K (X → K) where
  carrier := {v | ∑ x, v x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change ∑ x, v x = 0 at hv
    change ∑ x, w x = 0 at hw
    change ∑ x, (v x + w x) = 0
    rw [sum_add_distrib,hv,hw,add_zero]
  smul_mem' := by
    intro c v hv
    change ∑ x, v x = 0 at hv
    change ∑ x, c • v x = 0
    rw [← smul_sum,hv,smul_zero]

def onKernel (G K X : Type) [Group G] [Field K] [Fintype X] [MulAction G X] :
    Representation K G (omega K X) where
  toFun g :=
    { toFun := fun v => ⟨fun i => v.val (g⁻¹ • i),
        (Equiv.sum_comp (toPerm g⁻¹ : Equiv.Perm X) v.val).trans v.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    change v.val ((1 : G)⁻¹ • x) = v.val x
    rw [inv_one,one_smul]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    change v.val ((g*h)⁻¹ • x) = v.val (h⁻¹ • g⁻¹ • x)
    rw [_root_.mul_inv_rev,mul_smul]

variable [DecidableEq X]

theorem bottom (v : X ⊕ Unit → K) :
    lin (aug X K) v (Sum.inr ()) = ∑ x, v (Sum.inl x) := by
  change ∑ j, aug X K _ j * v j = _
  rw [Fintype.sum_sum_type]
  simp [aug]

theorem side (v : X ⊕ Unit → K) (x : X) :
    lin (aug X K) v (Sum.inl x) = 0 := by
  change ∑ j, aug X K _ j * v j = _
  rw [Fintype.sum_sum_type]
  simp [aug]

theorem dual_side (v : X ⊕ Unit → K) (x : X) :
    lin (aug X K)ᵀ v (Sum.inl x) = v (Sum.inr ()) := by
  change ∑ j, (aug X K)ᵀ _ j * v j = _
  rw [Fintype.sum_sum_type]
  simp [aug]

theorem dual_bottom (v : X ⊕ Unit → K) :
    lin (aug X K)ᵀ v (Sum.inr ()) = 0 := by
  change ∑ j, (aug X K)ᵀ _ j * v j = _
  rw [Fintype.sum_sum_type]
  simp [aug]

end Dade

end LieVertices

end
end CommutingLifts
