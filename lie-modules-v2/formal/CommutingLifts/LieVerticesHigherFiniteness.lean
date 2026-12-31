module

public import CommutingLifts.LieVerticesHigherRelabel

/-!
# Finiteness and freeness propagate from the bottom coefficient module
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G H A M : Type} [CommRing R] [Group G] [Group H] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

namespace Tower

variable {p r a : ℕ} {base : Rep R G A} {ρ : Rep R H M}

theorem groupFinite [Finite G] (t : Tower p r base ρ a) : Finite H := by
  induction t with
  | root => exact inferInstance
  | change t e h => exact Finite.of_equiv _ e.φ.toEquiv
  | extend t e s hs hb hi h => exact inferInstance

theorem coeffFinite [IsNoetherianRing R] [Module.Finite R A] (t : Tower p r base ρ a) :
    Module.Finite R M := by
  induction t with
  | root => exact inferInstance
  | change t e h => exact Module.Finite.equiv e.e
  | extend t e s hs hb hi h => exact Module.Finite.of_injective e.i e.injective

theorem coeffFree [IsDomain R] [IsPrincipalIdealRing R] [Free R A] [Module.Finite R A]
    (t : Tower p r base ρ a) : Free R M := by
  induction t with
  | root => exact inferInstance
  | change t e h => exact Free.of_equiv e.e
  | extend t e s hs hb hi h =>
    let := t.coeffFinite
    exact Free.of_equiv e.equiv.symm

end Tower

end
end CommutingLifts.LieVertices.Higher
