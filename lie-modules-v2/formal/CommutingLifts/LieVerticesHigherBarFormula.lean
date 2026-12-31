module

public import CommutingLifts.LieVerticesHigherBarFaces

/-!
# The coinduced resolution differential is the normalized bar formula
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Bar

open Standard

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]

/-- The differential of the standard coinduced resolution is the
normalized inhomogeneous differential, signed from the right. -/
theorem formula (n : ℕ) (ρ : Rep R G A) (x : Word G n → A)
    (w : Word G (n+1)) :
    diff R G (n+1) ρ x w =
      faces R G n x w + (-1 : R)^(n+1) • ρ w.2.val (x w.1) := by
  induction n generalizing A with
  | zero =>
    change x w.1 - ρ w.2.val (x w.1) = x () + (-1:R)^1 • ρ w.2.val (x w.1)
    have he : w.1 = () := by cases w.1; rfl
    rw [he,pow_one,neg_smul,one_smul,sub_eq_add_neg]
  | succ n ih =>
    change diff R G (n+1) (shift ρ) (nest R x) w.1 w.2 = _
    rw [ih,Pi.add_apply,Pi.smul_apply,eval_faces,shift_value]
    simp only [faces]
    rw [smul_sub,← add_sub_assoc,sub_eq_add_neg,pow_succ (-1:R) (n+1),mul_neg_one,neg_smul]
    rfl

end Bar

end
end CommutingLifts.LieVertices.Higher
