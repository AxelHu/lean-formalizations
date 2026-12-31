module
public import CommutingLifts.LieVerticesGreenPair

/-!
# Detection of idempotents by eliminating one visible primitive coordinate at a time.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual
namespace Green

variable {R S : Type} [Ring R] [Ring S] (φ : R →+* S)

def Detect (e : R) : Prop :=
  ∀ x, Inside e x → IsIdempotentElem x → φ x = 0 → x = 0

theorem Detect.below {e u : R} (h : Detect φ e) (hi : Inside e u) : Detect φ u :=
  fun x hx => h x (hi.restrict hx)

theorem eliminate [StablePowers R] {e u : R} (he : Primitive e) (hne : φ e ≠ 0)
    (hu : IsIdempotentElem u) (h : Detect φ u) : Detect φ (e + u) := by
  intro x hx hi hz
  have he' : Inside e (e - e * x * e) := by
    have hi' := Inside.sandwich he.idem x
    exact ⟨by rw [mul_sub,he.idem.eq,hi'.1],by rw [sub_mul,he.idem.eq,hi'.2]⟩
  have hw : φ (e - e * x * e) = φ e := by simp [hz]
  obtain ⟨a,ha⟩ := he.inverse_of_image he' φ (by rw [hw]; exact he.idem.map _) (by rwa [hw])
  let v := x + x * a * e * x
  have vx : v * x = v := by dsimp [v]; rw [add_mul,hi.eq,mul_assoc,hi.eq]
  have xv : x * v = v := by
    dsimp [v]; rw [mul_add,hi.eq,← mul_assoc,← mul_assoc,← mul_assoc,hi.eq]
  have hx' : x * u * x = x - x * e * x := by
    rw [eq_sub_iff_add_eq',← add_mul,← mul_add,hx.2,hi.eq]
  have heq : e * (x * u * x) = (e - e * x * e) * x := by
    rw [hx',mul_sub,sub_mul,← mul_assoc,← mul_assoc]
  have vu : v * u * x = x := by
    change (x + x * a * e * x) * u * x = x
    rw [add_mul,add_mul,mul_assoc (x * a * e * x),mul_assoc (x * a * e) x,
      ← mul_assoc x u x,mul_assoc (x * a) e,heq,← mul_assoc _ _ x,
      mul_assoc x a,ha,hx',sub_add_cancel]
  clear_value v
  have vuv : v * u * v = v := by
    calc
      _ = v * u * (x * v) := by rw [xv]
      _ = v := by rw [← mul_assoc,vu,xv]
  have hv : φ v = 0 := by rw [← vx,map_mul,hz,mul_zero]
  have hh := h (u * v * u)
    ⟨by rw [← mul_assoc,← mul_assoc,hu.eq],by rw [mul_assoc,hu.eq]⟩
    (by change _ * _ = _
        rw [← mul_assoc,← mul_assoc,mul_assoc _ u u,hu.eq,mul_assoc u v u,
          mul_assoc u _ v,vuv,mul_assoc])
    (by rw [map_mul,map_mul,hv,mul_zero,zero_mul])
  calc
    x = v * (u * v * u) * x := by rw [← mul_assoc,← mul_assoc,vuv,vu]
    _ = 0 := by rw [hh,mul_zero,zero_mul]

end Green

end LieVertices

end
end CommutingLifts
