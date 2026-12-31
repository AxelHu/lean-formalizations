module
public import CommutingLifts.LieVerticesGreenSingle

/-!
# Reflect primitive projectors across equivalent local images.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual MulAction
namespace Green

variable {G A : Type} [Group G] [Ring A] [MulSemiringAction G A]
    [Fintype G] (P : Subgroup G)

theorem equivalent {R : Type} [Ring R] {e f : R} (he : Primitive e)
    (hf : IsIdempotentElem f) (h : Same e f) : Primitive f := by
  obtain ⟨x,y,ha,hb⟩ := h
  have h₁ := sandwiched_mul he.idem hf ha hb
  have h₂ := sandwiched_mul hf he.idem hb ha
  let a := e * x * f
  let b := f * y * e
  change a * b = e at h₁
  change b * a = f at h₂
  have l : e * a = a := by dsimp [a]; rw [← mul_assoc,← mul_assoc,he.idem.eq]
  have r : b * e = b := by dsimp [b]; rw [mul_assoc,he.idem.eq]
  refine ⟨fun hf0 => he.nonzero (by rw [← h₁]; dsimp [a]; rw [hf0,mul_zero,zero_mul]),
    hf,fun z hz hi hn => ?_⟩
  clear_value a b
  have retract : b * (a * z * b) * a = z := by
    rw [← mul_assoc,← mul_assoc,h₂,hz.1,mul_assoc,h₂,hz.2]
  have eq := he.minimal (a * z * b)
    ⟨by rw [← mul_assoc,← mul_assoc,l],by rw [mul_assoc,r]⟩
    (by
      change _ * _ = _
      rw [← mul_assoc,← mul_assoc,mul_assoc _ b a,h₂,mul_assoc _ z f,hz.2,
        mul_assoc _ z z,hi.eq]) (fun h0 => hn (by rw [← retract,h0,mul_zero,zero_mul]))
  rw [← retract,eq,r,h₂]

theorem detects {R S : Type} [Ring R] [Ring S] (φ : R →+* S)
    {e : R} (he : IsIdempotentElem e) (h : Primitive (φ e))
    (detect : ∀ x, Inside e x → IsIdempotentElem x → φ x = 0 → x = 0) :
    Primitive e := by
  refine ⟨fun h0 => h.nonzero (by rw [h0,map_zero]),he,fun x hx hi hn => ?_⟩
  have hφ := h.minimal _ (hx.map φ) (hi.map φ) (mt (detect x hx hi) hn)
  obtain ⟨hu,hv,_⟩ := split_difference he hx hi hn
  exact (sub_eq_zero.mp (detect _ hu hv (by rw [map_sub,hφ,sub_self]))).symm

theorem in_norm {x y : localRing P A} (h : InNorm x) (hs : Same x y)
    (hy : IsIdempotentElem y) : InNorm y := by
  obtain ⟨a,b,ha,hb⟩ := hs
  have he := (h.left b).right a
  rwa [← ha,← mul_assoc,hb,mul_assoc,hb,hy.eq] at he

end Green

end LieVertices

end
end CommutingLifts
