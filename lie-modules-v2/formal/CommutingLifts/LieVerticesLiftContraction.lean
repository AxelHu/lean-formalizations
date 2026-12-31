module
public import CommutingLifts.LieVerticesLiftSandwich

/-!
# A one-layer deformation retract from an invertible test operator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Matrix
namespace HomotopyLift

variable {R X : Type} [CommRing R] {w : X → ℤ} {n j k : ℤ}

local notation "M" => Matrix X X R

variable [Fintype X] [DecidableEq X] {d h e z : Matrix X X R}

variable (sd : Degree w (-1) d) (sh : Degree w 1 h) (se : Degree w 0 e)
    (he : Rows w n e) (sq : d*d = 0)
    (hz : unitTest d h e * z = 1) (hz' : z * unitTest d h e = 1)

structure Contraction (w : X → ℤ) (d : M) (n : ℤ) (r : M) : Prop where
  closed : d*r = 0
  kills : r*d = 0
  homotopy : ∃ t, r + (d*t + t*d) = 1
  layer : ∀ i l, r i l ≠ 0 → w i = n ∧ w l = n

theorem Contraction.cube {r : M} (c : Contraction w d n r) : r*r*r = r*r := by
  obtain ⟨t,ht⟩ := c.homotopy
  have h := congrArg (fun x => r * x * r) ht
  rw [mul_add,mul_add,← Matrix.mul_assoc r d,c.kills,Matrix.zero_mul,zero_add,
    add_mul,Matrix.mul_assoc r (t*d) r,Matrix.mul_assoc t d r,c.closed,Matrix.mul_zero,
    Matrix.mul_zero,add_zero,Matrix.mul_one] at h
  exact h

theorem Contraction.normal {r : M} (c : Contraction w d n r) (sq : d*d = 0) :
    Contraction w d n (r*r) ∧ IsIdempotentElem (r*r) := by
  have hi : IsIdempotentElem (r*r) := by
    change r*r*(r*r) = r*r
    rw [← Matrix.mul_assoc,c.cube,c.cube]
  obtain ⟨t,ht⟩ := c.homotopy
  have he : miss d t = r := (sub_eq_of_eq_add ht.symm)
  refine ⟨⟨by rw [← Matrix.mul_assoc,c.closed,Matrix.zero_mul],
    by rw [Matrix.mul_assoc,c.kills,Matrix.mul_zero],?_,?_⟩,hi⟩
  · refine ⟨t + miss d t * t,?_⟩
    rw [← he,miss_product sq,miss,sub_add_cancel]
  · intro i l hn
    rw [Matrix.mul_apply] at hn
    obtain ⟨j,_,hv⟩ := exists_ne_zero_of_sum_ne_zero hn
    exact ⟨(c.layer i j (left_ne_zero_of_mul hv)).1,
      (c.layer j l (right_ne_zero_of_mul hv)).2⟩

include sd sq in
theorem concentrated_error {t : M}
    (h : ∀ i l, miss d t i l ≠ 0 → w i = n ∧ w l = n) :
    Contraction w d n (miss d t) := by
  have he : Rows w n (miss d t) := fun i l hi => by
    by_contra hv
    exact hi (h i l hv).1
  have hc : d * miss d t = 0 := by
    ext i l
    rw [Matrix.zero_apply]
    by_cases hi : w i = n
    · exact sd.left he i l (by omega)
    · rw [miss_commutes sq]
      exact he.mul d i l hi
  exact ⟨hc,(miss_commutes sq t).symm.trans hc,⟨t,sub_add_cancel _ _⟩,h⟩

include sd sh se he sq in
theorem retract (hu : IsUnit (unitTest d h e)) : ∃ r, Contraction w d n r := by
  obtain ⟨u,hu⟩ := hu
  let z := (↑u⁻¹ : M)
  have hz : unitTest d h e * z = 1 := hu ▸ u.val_inv
  have hz' : z * unitTest d h e = 1 := hu ▸ u.inv_val
  refine ⟨_,concentrated_error (n := n) sd sq (t := h*z + miss d (h*z)*(z*h)) ?_⟩
  rw [← miss_product sq]
  exact isolate sd sh se he sq hz hz'

theorem Contraction.change {r : M} (c : Contraction w d n r)
    {S : Type} [CommRing S] (f : R →+* S) :
    Contraction w (f.mapMatrix d) n (f.mapMatrix r) where
  closed := by rw [← map_mul,c.closed,map_zero]
  kills := by rw [← map_mul,c.kills,map_zero]
  homotopy := by
    obtain ⟨t,ht⟩ := c.homotopy
    exact ⟨f.mapMatrix t,by rw [← map_mul,← map_mul,← map_add,← map_add,ht,map_one]⟩
  layer i l hn := c.layer i l (fun hz => hn (show f (r i l) = 0 by rw [hz,map_zero]))

theorem Contraction.field {K : Type} [Field K] {a b : Matrix X X K} (c : Contraction w a n b) :
    Box.Pin w a n b := ⟨c.closed,c.kills,c.homotopy,c.layer⟩

end HomotopyLift

end LieVertices

end
end CommutingLifts
