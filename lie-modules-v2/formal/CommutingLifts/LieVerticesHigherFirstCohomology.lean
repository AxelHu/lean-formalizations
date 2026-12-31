module

public import CommutingLifts.LieVerticesHigherChineseRemainder
public import CommutingLifts.LieVerticesHigherFirstFactor

/-!
# The complete first cohomology group from invariant ranks
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [AddCommGroup A]
    [Module.Free ℤ A] [Module.Finite ℤ A] (ρ : Rep ℤ G A) {m : ℕ}

/-- A uniform, finite additive decomposition of first cohomology. Each
multiplicity is computed entirely from the two invariant spaces. -/
def first_cohomology (h : Charts ρ m) :
    GroupH ρ 1 ≃ₗ[ℤ] ((p : Primary.Index (Fintype.card G)) →
      Fin (Residue.difference p.val ρ) → ZMod p.val) :=
  let e := Primary.split _ (radical_killed ρ m h 0) Fintype.card_ne_zero
  let w (p : Primary.Index (Fintype.card G)) :=
    Residue.firstFactor p.val ρ (Primary.prime _ p) (squarefree_exponent ρ m h 0)
  e.trans (LinearEquiv.piCongrRight w)

end
end CommutingLifts.LieVertices.Higher
