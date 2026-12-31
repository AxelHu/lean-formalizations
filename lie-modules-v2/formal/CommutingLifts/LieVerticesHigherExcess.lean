module

public import CommutingLifts.LieVerticesHigherReductionAction
public import Mathlib.Algebra.Field.ZMod

/-!
# The modular invariant excess is the rank of the full p-primary first cohomology
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Residue

variable {G A : Type} [Group G] [AddCommGroup A] (p : ℕ) (ρ : Rep ℤ G A)

attribute [local instance] quotientModule

variable [Fintype G] [Module.Free ℤ A] [Module.Finite ℤ A]
    (hp : p.Prime) (he : Squarefree (AddMonoid.exponent (GroupH ρ 1)))

def excessIso : fixedSub (action p ρ) ≃ₗ[ℤ]
    (Fin (finrank ℤ (fixedSub ρ)) → ZMod p) × primary p (GroupH ρ 1) := by
  let e := (invariants p ρ).trans (fixedIso (reduced (p : ℤ) ρ)).symm
  have hreg : IsSMulRegular A (p : ℤ) := smul_right_injective _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  let f := e.trans (uct (p : ℤ) ρ hreg 0)
  let a := (reduceEquiv (p : ℤ) (fixedIso ρ)).trans (free p)
  let b := (LinearEquiv.ofEq _ _ (primary_eq p (GroupH ρ 1) hp he)).symm
  exact f.trans (LinearEquiv.prodCongr a b)

include hp he in
theorem excess :
    letI := primaryModule p (GroupH ρ 1) hp he
    finrank (ZMod p) (fixedSub (action p ρ)) =
      finrank ℤ (fixedSub ρ) + finrank (ZMod p) (primary p (GroupH ρ 1)) := by
  let : Fact p.Prime := ⟨hp⟩
  let := primaryModule p (GroupH ρ 1) hp he
  let := finite_positive ρ 0
  let : Module.Finite (ZMod p) (primary p (GroupH ρ 1)) := Module.Finite.of_finite
  let e := scalar p (excessIso p ρ hp he)
  rw [e.finrank_eq,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]

end Residue

end
end CommutingLifts.LieVertices.Higher
