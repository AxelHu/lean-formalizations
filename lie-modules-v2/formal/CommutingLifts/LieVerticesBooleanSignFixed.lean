module

public import CommutingLifts.LieVerticesBooleanSignOrbit

/-!
# Cohomology of the actual fixed flags over any field
-/

@[expose] public section

namespace CommutingLifts.LieVertices.BooleanSign
noncomputable section

open Finset Module Differential FlagAction MulAction Equiv Flags
open scoped Classical Flags.Symmetry Flags.Boolean

open Symmetry Actual Partition

abbrev FixedCoh {G : Type} [Group G] (P : Subgroup G) (X K : Type) [MulAction G X]
    [Fintype X] [Field K] := Homology (lin (fixedMatrix P X K))

variable {G : Type} [Group G] (K X : Type) [Field K] [MulAction G X] [Fintype X]
    (P : Subgroup G)

/-- Identify the fixed cohomology with the Boolean line on the orbit set. -/
def orbitLine : Coh (Index P X) K ≃ₗ[K] FixedCoh P X K :=
  Move.hom (d := mat (Set (Index P X)) K) (e := fixedMatrix P X K)
    (fixedFlags P X) (fixed_entries X K P)

theorem fixed_dimension : finrank K (FixedCoh P X K) = 1 :=
  (orbitLine K X P).finrank_eq.symm.trans (Boolean.line K)

/-- The genuine Weyl action on fixed flags. Its differential squares to zero
by the order identification, with no restriction on the characteristic. -/
def fixedRep : Representation K (Weyl P) (FixedCoh P X K) :=
  rho (d := fixedMatrix P X K) (weylHom P (Full (Set X)))
    (weyl_entries (matrix (G := G) K)) (fixed_square X K P)

end
end CommutingLifts.LieVertices.BooleanSign
