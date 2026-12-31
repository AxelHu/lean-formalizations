module

public import CommutingLifts.LieVerticesBooleanSignFixedAction
public import CommutingLifts.LieVerticesBooleanSignSystem
public import CommutingLifts.LieVerticesWeylCoordinates

/-!
# The normalizer and Weyl actions on Boolean fixed cohomology
-/

@[expose] public section

namespace CommutingLifts.LieVertices.BooleanSign
noncomputable section

open Finset Module Differential FlagAction MulAction Equiv Flags
open scoped Classical Flags.Symmetry Flags.Boolean

open Symmetry Actual Partition

section
variable {G : Type} [Group G] (K X : Type) [Field K] [MulAction G X] [Fintype X]
    {P : Subgroup G} {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)

/-- Comparison with the given p-local cochain representation. -/
theorem inner_eq :
    inner hp (d := mat (Set X) K) (matrix (G := G) K) (square K _ _) =
      fixedRep K X P := rfl

theorem normalizer (g : NormGroup P) :
    inner hp (d := mat (Set X) K) (matrix (G := G) K) (square K _ _) (toWeyl P g) =
      (Perm.sign (Normal.slots P X g) : ℤ) • LinearMap.id :=
  fixed_rep K X g

theorem up_inner (g : NormGroup P) :
    inner hp (up G (Set X) K).hd (up G (Set X) K).square (toWeyl P g) =
      (Perm.sign (Normal.slots P X g) : ℤ) • LinearMap.id :=
  normalizer K X hp g

theorem normalizer_apply (g : NormGroup P) (v : FixedCoh P X K) :
    inner hp (d := mat (Set X) K) (matrix (G := G) K) (square K _ _) (toWeyl P g) v =
      (Perm.sign (Normal.slots P X g) : ℤ) • v :=
  LinearMap.congr_fun (normalizer K X hp g) v
end

variable (K : Type) [Field K] {X : Type} [Fintype X] {P : Subgroup (Perm X)}

/-- The quotient action, in the same coordinates as the permutation
of orbit labels used in the Weyl group model. -/
theorem fixed_weyl (w : Weyl P) :
    fixedRep K X P w = (Perm.sign (Normal.onSlots P w) : ℤ) • LinearMap.id := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective w
  exact fixed_rep K X g

variable {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)

theorem weyl (w : Weyl P) :
    inner hp (d := mat (Set X) K) (matrix (G := Perm X) K) (square K _ _) w =
      (Perm.sign (Normal.onSlots P w) : ℤ) • LinearMap.id :=
  fixed_weyl K w

theorem weyl_apply (w : Weyl P) (v : FixedCoh P X K) :
    inner hp (d := mat (Set X) K) (matrix (G := Perm X) K) (square K _ _) w v =
      (Perm.sign (Normal.onSlots P w) : ℤ) • v :=
  LinearMap.congr_fun (weyl K hp w) v

end
end CommutingLifts.LieVertices.BooleanSign
