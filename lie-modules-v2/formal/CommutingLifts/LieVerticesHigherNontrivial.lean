module

public import CommutingLifts.LieVerticesHigherOrdinary

/-!
# The integral theorem with nontrivial cyclic character
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Tower

open Series

variable {R B H M : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Group B] [Fintype B] [Group H] [AddCommGroup M] [Module R M]
    {p a : ℕ} {ρ : Rep R H M} {χ : B →* Rˣ}

def twisted (t : Tower p 1 (Character.source χ) ρ a)
    (s : B) (hs : Generates s) (hn : χ s ≠ 1)
    (hb : Fintype.card B = p) (hp : (p : R) ≠ 0) :
    Twist ρ p a (Character.q χ s) := by
  have hd : Character.q χ s ∣ (p : R) := hb ▸ Character.divides χ s hs hn
  induction t with
  | root => exact Character.base χ s hs hn p
  | change t e h => exact e.law h
  | extend t e b hg hc hi h =>
    let := t.groupFinite
    let := t.coeffFinite
    let := t.coeffFree
    exact twist_step e b hg hc (smul_right_injective _ hp) hd hi h

end Tower

end
end CommutingLifts.LieVertices.Higher
