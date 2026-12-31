module

public import CommutingLifts.LieVerticesHigherUnitImage
public import CommutingLifts.LieVerticesHigherShears

/-!
# Eliminating the last coordinate of a character by a shear
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B : Type} [CommRing R] [IsDomain R] [CommGroup G]
    [CommGroup B] [Fintype B]

namespace Character

variable (χ : G × B →* Rˣ)

variable [Finite G] (hp : (Fintype.card B).Prime)
    (hg : ∀ g : G, g ^ Fintype.card B = 1) (hn : vertical χ ≠ 1)

def horizontal : G →* B :=
  (lineEquiv χ hp hg hn).symm.toMonoidHom.comp (χ.rangeRestrict.comp (MonoidHom.inl G B))

include hp hg hn in
theorem factor (x : G) (b : B) :
    χ (x,b) = vertical χ (horizontal χ hp hg hn x * b) := by
  have he : vertical χ (horizontal χ hp hg hn x) = χ (x,1) :=
    congrArg Subtype.val ((lineEquiv χ hp hg hn).apply_symm_apply
      (χ.rangeRestrict (x,1)))
  rw [map_mul,he]
  change χ (x,b) = χ (x,1) * χ (1,b)
  rw [← map_mul]
  simp

include hp hg hn in
theorem rotate (j : B →* G) (f : G →* B) (hj : ∀ b, f (j b) = b)
    (x : G) (b : B) :
    χ (Shear.rotate j f (horizontal χ hp hg hn) (x,b)) = vertical χ (f x) := by
  rw [Shear.rotate_apply,factor χ hp hg hn]
  congr 1
  rw [map_mul f,map_inv,hj]
  rw [← mul_assoc b,mul_comm b,mul_assoc (f x),mul_inv_cancel,mul_one,
    ← mul_assoc,mul_comm _ (f x),mul_assoc,mul_inv_cancel,mul_one]

end Character

end
end CommutingLifts.LieVertices.Higher
