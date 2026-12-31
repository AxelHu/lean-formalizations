module

public import CommutingLifts.LieVerticesHigherFiniteness

/-!
# The untwisted integral and field theorems for line towers
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Tower

open Series

variable {R G H M : Type} [CommRing R] [Group G] [Group H] [AddCommGroup M] [Module R M]
    {p a : ℕ} {ρ : Rep R H M}

def plain [IsDomain R] [IsPrincipalIdealRing R] [Subsingleton G]
    {σ : Rep R G R} (t : Tower p 0 σ ρ a) (hp : (p : R) ≠ 0) :
    Plain ρ p a (p : R) := by
  induction t with
  | root => exact Series.base σ _ _
  | change t e h => exact e.law h
  | extend t e s hs hb hi h =>
    let := t.groupFinite
    let := t.coeffFinite
    let := t.coeffFree
    exact plain_step e s hs hb (smul_right_injective _ hp) (dvd_refl _) hi h

variable {k N : Type} [Field k] [AddCommGroup N] [Module k N]

theorem modular [Subsingleton G] {σ : Rep k G k} {τ : Rep k H N}
    (t : Tower p 0 σ τ a) (hp : (p : k) = 0) : gen (dim τ) = P p a := by
  induction t with
  | root => exact base_mod σ p
  | change t e h =>
    have he := funext fun n => (e.iso n).finrank_eq
    exact (congrArg gen he.symm).trans h
  | extend t e s hs hb hi h =>
    let := t.groupFinite
    let := t.coeffFinite
    exact mod_step e s hs (by rw [hb,hp]) hi h

end Tower

end
end CommutingLifts.LieVertices.Higher
