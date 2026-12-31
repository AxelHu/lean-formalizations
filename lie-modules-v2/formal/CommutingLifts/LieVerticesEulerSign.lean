module
public import CommutingLifts.LieVerticesEulerTrace

/-!
# Parity acts on homology by the sign of the unique surviving degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
namespace Euler

variable {K : Type} [Field K]

variable {X : Type} [Fintype X] [DecidableEq X] {d : Matrix X X K}
    {w : X → ℤ} {n : ℤ} (r : Retraction (lin d))

theorem negative (hd : Step w d) (x : X → K) :
    lin (Box.sign w K) (lin d x) = -(lin d (lin (Box.sign w K) x)) := by
  have he := eq_neg_of_add_eq_zero_right (Box.sign_d hd)
  change Box.sign w K *ᵥ (d *ᵥ x) = -(d *ᵥ (Box.sign w K *ᵥ x))
  rw [mulVec_mulVec,he,Matrix.neg_mulVec,← mulVec_mulVec]

theorem on_cycles (hd : Step w d) (hc : Concentrated w d n) {x : X → K}
    (hx : lin d x = 0) :
    r.π (lin (Box.sign w K) x) = (-1 : K)^n • r.π x := by
  obtain ⟨u,hu,hb,v,hv⟩ := hc.1 x hx
  have hu' : lin d u = 0 := hu
  have hv' : lin d v = x-u := hv
  have h : lin (Box.sign w K) u - (-1 : K)^n • u ∈ LinearMap.range (lin d) := by
    apply hc.2
    · change lin d _ = 0
      rw [map_sub,map_smul,Box.signed_cycle hd hu',hu',smul_zero,sub_zero]
    · intro i hi
      change (Box.sign w K *ᵥ u) i - (-1 : K)^n * u i = 0
      rw [Box.sign,mulVec_diagonal]
      by_cases eq : w i = n
      · rw [eq,sub_self]
      rw [hb i (by omega),mul_zero,mul_zero,sub_zero]
  obtain ⟨z,hz⟩ := h
  have hp := r.kills z
  rw [hz,map_sub,map_smul,sub_eq_zero] at hp
  rw [← sub_add_cancel x u,← hv',map_add,negative hd,map_add,map_neg,r.kills,
    neg_zero,zero_add,hp,map_add,r.kills,zero_add]

end Euler

end LieVertices

end
end CommutingLifts
