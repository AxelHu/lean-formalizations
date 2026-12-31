module
public import CommutingLifts.LieVerticesBundleWeyl
public import CommutingLifts.LieVerticesBundleFunctions
public import CommutingLifts.LieVerticesNorms

/-!
# Testing a full norm on coordinates intertwined over distinct subgroups
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Bundle

variable {G X K : Type} [Group G] {P V : Subgroup G}
variable (i : fixedPoints V (G ⧸ P))

theorem back_slot (h : P) : back i h • i.val = i.val := by
  conv_lhs => rhs; rw [← rep_mk i.val]
  change ((back i h * rep i.val : G) : G ⧸ P) = i.val
  refine Eq.trans ?_ (rep_mk i.val)
  apply Eq.symm
  apply QuotientGroup.eq.mpr
  change (rep i.val)⁻¹ * (rep i.val * h.val * (rep i.val)⁻¹ * rep i.val) ∈ P
  rw [inv_mul_cancel_right,inv_mul_cancel_left]
  exact h.property

theorem back_twist (h : P) : twist (back i h) i.val = h := by
  apply Subtype.ext
  simp only [twist,back_slot]
  change (rep i.val)⁻¹ * (rep i.val * h.val * (rep i.val)⁻¹ * rep i.val) = _
  rw [inv_mul_cancel_right,inv_mul_cancel_left]

theorem back_label [MulAction P X] (g : Weyl (seen i))
    (x : fixedPoints (seen i) X) :
    weylHom V (Cell P X) (intoWeyl i g) (embed i x) =
      embed i (weylHom (seen i) X g x) := by
  obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective g
  apply Subtype.ext
  change Cell.mk (back i h.val • i.val) (twist (back i h.val) i.val • x.val) =
    Cell.mk i.val (h.val • x.val)
  rw [back_slot,back_twist]

section
variable {A B U W : Type} [Group A] [Group B] [Fintype A] [Fintype B] [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (u : Representation K A U) (w : Representation K B W)
    (j : B →* A) (hj : Function.Injective j) (f : U →ₗ[K] W)
    (hf : ∀ h v, f (u (j h) v) = w h (f v))

include hj hf in
theorem restrict_norm (hz : (∑ g, w g) = 0) (v : U) :
    f ((∑ g, u g) v) = 0 := by
  let e := MonoidHom.ofInjective hj
  obtain ⟨x,hx⟩ := Norms.maps_to_norm u j.range v
  change f (u.norm v) = 0
  rw [← hx,Norms.norm_apply,map_sum]
  have h := LinearMap.congr_fun hz (f x)
  rw [LinearMap.sum_apply] at h
  refine Eq.trans ?_ h
  refine Finset.sum_bij' (fun h _ => e.symm h) (fun g _ => e g)
    (by simp) (by simp) (by simp) (by simp) ?_
  intro h _
  obtain ⟨g,rfl⟩ := e.surjective h
  rw [e.symm_apply_apply]
  exact hf g x

end
end Bundle

end LieVertices

end
end CommutingLifts
