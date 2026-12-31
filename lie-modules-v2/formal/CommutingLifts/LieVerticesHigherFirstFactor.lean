module

public import CommutingLifts.LieVerticesHigherExcess

/-!
# The prime factor of the first cohomology from the invariant ranks
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Residue

variable {G A : Type} [Group G] [AddCommGroup A] (p : ℕ) (ρ : Rep ℤ G A)

attribute [local instance] quotientModule

def difference : ℕ :=
  finrank (ZMod p) (fixedSub (action p ρ)) - finrank ℤ (fixedSub ρ)

variable [Fintype G] [Module.Free ℤ A] [Module.Finite ℤ A]
    (hp : p.Prime) (he : Squarefree (AddMonoid.exponent (GroupH ρ 1)))

def firstFactor : KilledSub (p : ℤ) (GroupH ρ 1) ≃ₗ[ℤ] (Fin (difference p ρ) → ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let := primaryModule p (GroupH ρ 1) hp he
  let := finite_positive ρ 0
  let : Module.Finite (ZMod p) (primary p (GroupH ρ 1)) := Module.Finite.of_finite
  have h : difference p ρ = finrank (ZMod p) (primary p (GroupH ρ 1)) := by
    have e := excess p ρ hp he
    rw [difference,e,Nat.add_sub_cancel_left]
  rw [h]
  exact (LinearEquiv.ofEq _ _ (primary_eq p (GroupH ρ 1) hp he)).symm.trans
    ((Module.finBasis (ZMod p) (primary p (GroupH ρ 1))).equivFun.restrictScalars ℤ)

end Residue

end
end CommutingLifts.LieVertices.Higher
