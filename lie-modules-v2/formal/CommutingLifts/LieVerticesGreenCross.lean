module
public import CommutingLifts.LieVerticesGreenRoom

/-!
# Equivalence inside the full invariant algebra by off-diagonal maps.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Green

variable {G Y K : Type} [Group G] [Field K] [AddCommGroup Y] [Module K Y]
    [Module (MonoidAlgebra K G) Y] [IsScalarTower K (MonoidAlgebra K G) Y]

local notation "B" => Room K G Y

def liftRoom (t : End K (Y × (G → K)))
    (h : ∀ g : G, ∀ y : Y, ∀ f : G → K,
      t (act K G Y g y,fun w => f (g⁻¹*w)) =
        (act K G Y g (t (y,f)).1,fun w => (t (y,f)).2 (g⁻¹*w))) :
    invariantRing G (End K B) := by
  refine ⟨view.symm.conj t,Regular.invariant _ ?_⟩
  intro g
  apply LinearMap.ext
  intro v
  apply view.injective
  have ev (x : B) : view (view.symm.conj t x) = t (view x) :=
    LinearEquiv.apply_symm_apply view _
  simp only [LinearMap.comp_apply,view_move,ev]
  exact (h g (view v).1 (view v).2).symm

theorem liftRoom_apply (t : End K (Y × (G → K))) (h) (v : B) :
    view ((liftRoom t h).val v) = t (view v) :=
  LinearEquiv.apply_symm_apply view _

variable {I D V : Type} [Group D] [AddCommGroup V] [Module K V]
    {ρ : Representation K D V} {χ : D →* K} {c : Chart G I D}
    [Fintype D] [DecidableEq D] (b : Frame ρ)
    (z : c.Section χ ρ Y) (hs : ∀ d, χ d * χ d = 1)

include hs in
theorem crossing (u : invariantRing G (End K B))
    (h : ∀ x, view (u.val x) =
      (0,fun w => ∑ d : D, b.coeff d * (χ d * (view x).2 (w * c.inc d)))) :
    Same (west z.projector) u := by
  let s : End K (Y × (G → K)) :=
    (LinearMap.inl K Y _).comp ((z.retract b).comp (LinearMap.snd K _ _))
  let t : End K (Y × (G → K)) :=
    (LinearMap.inr K Y _).comp ((z.inject b).comp (LinearMap.fst K _ _))
  have h₁ : ∀ g : G, ∀ y : Y, ∀ f : G → K,
      s (act K G Y g y,fun w => f (g⁻¹*w)) =
        (act K G Y g (s (y,f)).1,fun w => (s (y,f)).2 (g⁻¹*w)) :=
    fun g _ f => Prod.ext (z.retract_move b g f) rfl
  have h₂ : ∀ g : G, ∀ y : Y, ∀ f : G → K,
      t (act K G Y g y,fun w => f (g⁻¹*w)) =
        (act K G Y g (t (y,f)).1,fun w => (t (y,f)).2 (g⁻¹*w)) :=
    fun g y _ => Prod.ext (map_zero (act K G Y g)).symm (funext (z.inject_move b hs g y))
  refine ⟨liftRoom s h₁,liftRoom t h₂,?_,?_⟩
  · apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply view.injective
    change view ((liftRoom s h₁).val ((liftRoom t h₂).val x)) = _
    rw [liftRoom_apply,liftRoom_apply,west_apply]
    exact Prod.ext (z.left_projector b hs (view x).1) rfl
  · apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply view.injective
    change view ((liftRoom t h₂).val ((liftRoom s h₁).val x)) = _
    rw [liftRoom_apply,liftRoom_apply,h]
    exact Prod.ext rfl (funext (z.right_projector b hs (view x).2))

theorem chain_same {A : Type} [Ring A] {x y z : A} (hx : IsIdempotentElem x)
    (hz : IsIdempotentElem z) (h : Same x y) (k : Same y z) : Same x z := by
  obtain ⟨a,b,hab,hba⟩ := h
  obtain ⟨c,d,hcd,hdc⟩ := k
  refine ⟨a*c,d*b,?_,?_⟩
  · rw [mul_assoc,← mul_assoc c,hcd,← hba,mul_assoc b,hab,← mul_assoc,hab,hx.eq]
  · rw [mul_assoc,← mul_assoc b,hba,← hcd,mul_assoc c,hdc,← mul_assoc,hdc,hz.eq]

end Green

end LieVertices

end
end CommutingLifts
