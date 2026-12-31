module

public import CommutingLifts.LieVerticesHigherPGroup

/-!
# Normalized bar cochains in explicit word coordinates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Bar

open Standard

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]

/-- A word of length n in nonidentity letters, stored from right to
left. Thus (w,g) means the usual bar word [g | w]. -/
abbrev Word (G : Type) [Group G] (n : ℕ) := ix G (n+1)

/-- The non-action faces, counted from the right. The rightmost face
drops the last letter of the usual bar word. Each internal face merges
adjacent letters, giving zero if their product is the identity. -/
def faces (R G : Type) [CommRing R] [Group G] :
    ∀ n, {A : Type} → [AddCommGroup A] → [Module R A] →
      (Word G n → A) → Word G (n+1) → A
  | 0, _, _, _, x, _ => x ()
  | n+1, _, _, _, x, w =>
    faces R G n (fun v => x (v,w.2)) w.1 +
      (-1 : R)^(n+1) • extend R (fun t => x (w.1.1,t)) (w.2.val * w.1.2.val)

theorem eval_faces {I : Type} (n : ℕ) (x : Word G n → I → A)
    (w : Word G (n+1)) (i : I) :
    faces R G n x w i = faces R G n (fun v => x v i) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [faces,faces,Pi.add_apply,Pi.smul_apply,ih]
    have he : extend R (fun t => x (w.1.1,t)) (w.2.val * w.1.2.val) i =
        extend R (fun t => x (w.1.1,t) i) (w.2.val * w.1.2.val) := by
      by_cases h : w.2.val * w.1.2.val = 1 <;> simp [extend,h]
    rw [he]

theorem shift_value (ρ : Rep R G A) (g b : Off G) (x : Off G → A) :
    shift ρ g.val x b = extend R x (b.val * g.val) - ρ b.val (x g) := by
  change extend R x (b.val * g.val) - ρ b.val (extend R x (1*g.val)) = _
  rw [one_mul]
  simp only [extend,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right g.property]

end Bar

end
end CommutingLifts.LieVertices.Higher
