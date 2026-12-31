module
public import CommutingLifts.LieVerticesOrbitTest

/-!
# Testing an arbitrary intertwiner on the fixed vectors of a p-group
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Regular
variable {G Z Y K : Type} [Group G] [Field K]
    [AddCommGroup Z] [Module K Z] [AddCommGroup Y] [Module K Y]
    [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem detect (hp : IsPGroup p G)
    (τ : Representation K G Z) (ρ : Representation K G Y)
    (T : Z →ₗ[K] Y) (ht : ∀ g x, T (τ g x) = ρ g (T x))
    (test : ∀ x, T x = 0 → (∀ g, τ g x = x) → x = 0) :
    Function.Injective T := by
  let σ : Representation K G (LinearMap.ker T) := {
    toFun g := (τ g).restrict (p := LinearMap.ker T) (q := LinearMap.ker T) (by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [ht,hx,map_zero])
    map_one' := by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (show τ 1 x.val = x.val by rw [map_one]; rfl)
    map_mul' g h := by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (show τ (g*h) x.val = τ g (τ h x.val) by rw [map_mul]; rfl)
  }
  intro x y h
  by_contra ne
  let z : LinearMap.ker T := ⟨x-y,by rw [LinearMap.mem_ker,map_sub,h,sub_self]⟩
  have nz : z ≠ 0 := fun e => ne (sub_eq_zero.mp (congrArg Subtype.val e))
  obtain ⟨w,hw,_,fix⟩ := Packet.kernel_fixed hp σ 0 (fun g _ => (map_zero _).symm) z nz rfl
  exact hw (Subtype.ext (test w.val w.property (fun g => congrArg Subtype.val (fix g))))

omit [Fintype G] [Fact p.Prime] [CharP K p] in
theorem injective_norm {T : Z →ₗ[K] Y}
    (diag : ∀ f : End K Z, ∃ l : End K Y, ∀ x, T (f x) = l (T x))
    (h : ∃ x, T x ≠ 0) : Function.Injective T := by
  obtain ⟨x,hx⟩ := h
  intro a b hab
  by_contra ne
  obtain ⟨q,hq⟩ := Module.Projective.exists_dual_eq_one K (sub_ne_zero.mpr ne)
  obtain ⟨l,hl⟩ := diag (q.smulRight x)
  have ht := hl (a-b)
  rw [LinearMap.smulRight_apply,hq,one_smul,map_sub,hab,sub_self,map_zero] at ht
  exact hx ht

end Regular

end LieVertices

end
end CommutingLifts
