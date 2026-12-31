module
public import CommutingLifts.LieVerticesBoxCycles

/-!
# Detect tensor classes and reconstruct their projected representatives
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

variable (a : Retraction (lin d)) (b : Retraction (lin e))
    (c : Retraction (lin (total w d e)))

def separate :
    (X × Y → K) →ₗ[K] Homology (lin d) ⊗[K] Homology (lin e) :=
  (TensorProduct.map a.π b.π).comp (grid X Y K).symm.toLinearMap

theorem sep_pure (v : X → K) (t : Y → K) :
    separate a b (pure v t) = a.π v ⊗ₜ[K] b.π t := by
  rw [separate,pure,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply,TensorProduct.map_tmul]

theorem sep_kills (w : X → ℤ) (v : X × Y → K) :
    separate a b (lin (total w d e) v) = 0 := by
  suffices h : (separate a b).comp (lin (total w d e)) = 0 from LinearMap.congr_fun h v
  apply Box.induction
  intro x y
  rw [LinearMap.comp_apply,product_rule,map_add,sep_pure,sep_pure,a.kills,b.kills,
    TensorProduct.zero_tmul,TensorProduct.tmul_zero,add_zero]
  rfl

theorem restore {V A : Type} [AddCommGroup V] [Module K V] [AddCommGroup A] [Module K A]
    {d : End K V} (r : Retraction d) (f : V →ₗ[K] A) (kill : ∀ v, f (d v) = 0)
    {v : V} (hv : d v = 0) : f (r.ι (r.π v)) = f v := by
  have h := congrArg f (r.homotopy v)
  rw [hv,map_zero,add_zero,map_add,kill,add_zero] at h
  exact h

theorem injective : Function.Injective (combine a b c) := by
  apply Function.LeftInverse.injective (g := (separate a b).comp c.ι)
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    rw [LinearMap.comp_apply,combine,LinearMap.comp_apply,LinearMap.comp_apply,
      TensorProduct.map_tmul]
    change separate a b (c.ι (c.π (pure (a.ι x) (b.ι y)))) = _
    rw [restore c _ (sep_kills a b w) (cycle w (a.closed _) (b.closed _)),
      sep_pure,a.retract,b.retract]
  | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]

theorem restored (f : Matrix X X K) (g : Matrix Y Y K)
    (hf : d * f = 0) (hg : e * g = 0) (hd : Step w d)
    (v : X × Y → K) :
    combine a b c (separate a b ((f ⊗ₖ g) *ᵥ v)) = c.π ((f ⊗ₖ g) *ᵥ v) := by
  suffices h : (combine a b c).comp ((separate a b).comp (lin (f ⊗ₖ g))) =
      c.π.comp (lin (f ⊗ₖ g)) from LinearMap.congr_fun h v
  apply Box.induction
  intro x y
  change combine a b c (separate a b ((f ⊗ₖ g) *ᵥ pure x y)) = c.π ((f ⊗ₖ g) *ᵥ pure x y)
  rw [distribute,sep_pure]
  exact pure_class a b c hd ((mulVec_mulVec x d f).trans (by rw [hf,zero_mulVec]))
    ((mulVec_mulVec y e g).trans (by rw [hg,zero_mulVec]))

end Box

end LieVertices

end
end CommutingLifts
