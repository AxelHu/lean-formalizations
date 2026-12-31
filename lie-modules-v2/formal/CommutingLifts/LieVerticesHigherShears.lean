module

public import CommutingLifts.LieVerticesHigherAllCohomology

/-!
# An automorphism moving a chosen line into a character kernel
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {G B : Type} [CommGroup G] [CommGroup B]

namespace Shear

def vertical (f : G →* B) : G × B ≃* G × B where
  toFun x := (x.1,x.2 * f x.1)
  invFun x := (x.1,x.2 * (f x.1)⁻¹)
  left_inv x := Prod.ext rfl (mul_inv_cancel_right _ _)
  right_inv x := Prod.ext rfl (inv_mul_cancel_right _ _)
  map_mul' x y := Prod.ext rfl (by simp only [Prod.fst_mul,Prod.snd_mul,map_mul]; ac_rfl)

def horizontal (j : B →* G) : G × B ≃* G × B :=
  (MulEquiv.prodComm : G × B ≃* B × G).trans
    ((vertical j⁻¹).trans MulEquiv.prodComm)

def rotate (j : B →* G) (f g : G →* B) :=
  (horizontal j).trans ((vertical f).trans (vertical g⁻¹))

theorem rotate_apply (j : B →* G) (f g : G →* B) (x : G) (b : B) :
    rotate j f g (x,b) = (x * (j b)⁻¹, b * f (x * (j b)⁻¹) * (g (x * (j b)⁻¹))⁻¹) := rfl

end Shear

end
end CommutingLifts.LieVertices.Higher
