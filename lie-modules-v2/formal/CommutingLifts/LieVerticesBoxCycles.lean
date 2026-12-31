module
public import CommutingLifts.LieVerticesBoxPure
public import CommutingLifts.LieVerticesBoxTotal

/-!
# Products of cycles descend to homology without equivariant choices
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction Matrix
open scoped TensorProduct Kronecker

namespace Box

variable {X Y K : Type} [Field K] [Fintype X] [Fintype Y]

open Cancellation
variable [DecidableEq X] [DecidableEq Y] {d : Matrix X X K} {e : Matrix Y Y K}
    {w : X → ℤ} {u : Y → ℤ} {n m : ℤ}

theorem product_rule (w : X → ℤ) (d : Matrix X X K) (e : Matrix Y Y K)
    (v : X → K) (t : Y → K) :
    lin (total w d e) (pure v t) =
      pure (lin d v) t + pure (lin (sign w K) v) (lin e t) := by
  change total w d e *ᵥ pure v t = _
  rw [total,add_mulVec,distribute,distribute,one_mulVec]
  rfl

theorem cycle (w : X → ℤ) {v : X → K} {t : Y → K}
    (hv : lin d v = 0) (ht : lin e t = 0) :
    lin (total w d e) (pure v t) = 0 := by
  rw [product_rule,hv,ht,left_zero,right_zero,zero_add]

theorem signed_cycle (hd : Step w d) {v : X → K} (hv : lin d v = 0) :
    lin d (lin (sign w K) v) = 0 := by
  change d *ᵥ (sign w K *ᵥ v) = 0
  rw [mulVec_mulVec,eq_neg_of_add_eq_zero_left (sign_d hd),Matrix.neg_mulVec,
    ← mulVec_mulVec,show d *ᵥ v = 0 from hv,mulVec_zero,neg_zero]

variable (a : Retraction (lin d)) (b : Retraction (lin e))
    (c : Retraction (lin (total w d e)))

theorem discard_left (v : X → K) {t : Y → K} (ht : lin e t = 0) :
    c.π (pure (lin d v) t) = 0 := by
  have h := c.kills (pure v t)
  rw [product_rule,ht,right_zero,add_zero] at h
  exact h

theorem discard_right (hd : Step w d) {v : X → K} (hv : lin d v = 0) (t : Y → K) :
    c.π (pure v (lin e t)) = 0 := by
  have h := c.kills (pure (lin (sign w K) v) t)
  have eq : lin (sign w K) (lin (sign w K) v) = v := by
    change sign w K *ᵥ (sign w K *ᵥ v) = v
    rw [mulVec_mulVec,sign_sq,one_mulVec]
  rw [product_rule,signed_cycle hd hv,left_zero,zero_add,eq] at h
  exact h

def combine :
    Homology (lin d) ⊗[K] Homology (lin e) →ₗ[K] Homology (lin (total w d e)) :=
  c.π.comp ((grid X Y K).toLinearMap.comp (TensorProduct.map a.ι b.ι))

theorem pure_class (hd : Step w d) {v : X → K} {t : Y → K}
    (hv : lin d v = 0) (ht : lin e t = 0) :
    combine a b c (a.π v ⊗ₜ[K] b.π t) = c.π (pure v t) := by
  rw [combine,LinearMap.comp_apply,LinearMap.comp_apply,TensorProduct.map_tmul]
  change c.π (pure (a.ι (a.π v)) (b.ι (b.π t))) = _
  have h₁ : c.π (pure v t) = c.π (pure (a.ι (a.π v)) t) := by
    have h := a.homotopy v
    rw [hv,map_zero,add_zero] at h
    conv => lhs; rw [← h]
    rw [pure,TensorProduct.add_tmul,map_add,map_add,← pure,← pure,discard_left c _ ht,add_zero]
  have h := b.homotopy t
  rw [ht,map_zero,add_zero] at h
  rw [h₁]
  conv => rhs; rw [← h]
  conv => rhs; rw [pure]
  rw [TensorProduct.tmul_add,map_add,map_add]
  exact (congrArg (fun z => c.π (pure (a.ι (a.π v)) (b.ι (b.π t))) + z)
    (discard_right c hd (a.closed _) (b.h t))).trans (add_zero _) |>.symm

end Box

end LieVertices

end
end CommutingLifts
