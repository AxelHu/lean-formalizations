module

public import CommutingLifts.LieVerticesBooleanSignFixed
public import CommutingLifts.LieVerticesBooleanSignTransport

/-!
# The sign of the induced permutation on the orbit set
-/

@[expose] public section

namespace CommutingLifts.LieVertices.BooleanSign
noncomputable section

open Finset Module Differential FlagAction MulAction Equiv Flags
open scoped Classical Flags.Symmetry Flags.Boolean

open Symmetry Actual Partition

variable {G : Type} [Group G] (K X : Type) [Field K] [MulAction G X] [Fintype X]
    {P : Subgroup G}

/-- Direct fixed-flag statement over every field and for every subgroup. -/
theorem fixed_hom (g : NormGroup P) :
    (Move.hom (d := fixedMatrix P X K) (e := fixedMatrix P X K)
      (weylHom P (Full (Set X)) (toWeyl P g))
      (weyl_entries (matrix (G := G) K) (toWeyl P g))).toLinearMap =
    (Perm.sign (Normal.slots P X g) : ℤ) • LinearMap.id := by
  let σ := Normal.slots P X g
  exact transport (d := mat (Set (Index P X)) K) (e := fixedMatrix P X K)
    (fixedFlags P X) (fixed_entries X K P)
    (toPerm σ) (weylHom P (Full (Set X)) (toWeyl P g))
    (matrix (G := Perm (Index P X)) K σ)
    (weyl_entries (matrix (G := G) K) (toWeyl P g))
    (flag_square X g) (Perm.sign σ : ℤ) (hom (X := Index P X) K σ)

theorem fixed_rep (g : NormGroup P) :
    fixedRep K X P (toWeyl P g) = (Perm.sign (Normal.slots P X g) : ℤ) • LinearMap.id :=
  rho_scalar (d := fixedMatrix P X K) (weylHom P (Full (Set X)))
    (weyl_entries (matrix (G := G) K)) (fixed_square X K P) (toWeyl P g)
    (Perm.sign (Normal.slots P X g) : ℤ) (fixed_hom K X g)

end
end CommutingLifts.LieVertices.BooleanSign
