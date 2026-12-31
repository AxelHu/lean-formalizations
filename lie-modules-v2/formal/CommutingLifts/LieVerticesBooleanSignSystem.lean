module

public import CommutingLifts.LieVerticesBooleanSignRelabel
public import CommutingLifts.LieVerticesBoxFlags

/-!
# The actual cochain system of the Boolean lattice
-/

@[expose] public section

namespace CommutingLifts.LieVertices.BooleanSign
noncomputable section

open Finset Module Differential FlagAction MulAction Equiv Flags
open scoped Classical Flags.Symmetry Flags.Boolean

open Symmetry

variable {G : Type} [Group G] (K X : Type) [Field K] [Fintype X]
    [DecidableEq X] [MulAction G X]

/-- The representation used by the cochain box construction. -/
theorem rep (g : G) :
    (up G (Set X) K).rep g = (Perm.sign (toPerm g : Perm X) : ℤ) • LinearMap.id :=
  natural K g

theorem rep_apply (g : G) (v : (up G (Set X) K).H) :
    (up G (Set X) K).rep g v = (Perm.sign (toPerm g : Perm X) : ℤ) • v :=
  LinearMap.congr_fun (rep K X g) v

end
end CommutingLifts.LieVertices.BooleanSign
