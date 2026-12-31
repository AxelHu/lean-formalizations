module

public import CommutingLifts.LieVerticesHigherZero

/-!
# The full derived recurrence for the kernel of the sum of augmentations
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B I A : Type} [CommRing R] [Group G] [CommGroup B] [AddCommGroup A] [Module R A]

namespace Line

variable (χ : Option I → G →* B) (ρ : Rep R G A)

open Tensor

variable [Fintype B] [Fintype I] (C : Model R G) (s : B) (hs : Generates s)

/-- The term of cyclic degree zero is present in the modular formula. -/
def derivedMod (hp : (Fintype.card B : R) = 0) (n : ℕ) :
    GroupH (recursion χ ρ) n ≃ₗ[R] (Option I → GroupH ρ n) × Slot.Family (groups ρ) 1 n := by
  cases n with
  | zero =>
    let := Slot.empty (show 0 < 1 by decide)
    exact (degreeZeroMod χ ρ hp).trans LinearEquiv.prodUnique.symm
  | succ n => exact positiveMod χ ρ s hs hp n

/-- Equation derived at every degree, as a module isomorphism.
The slot condition d+2j+2=n+1 means exactly d=n-1-2j≥0. -/
def derived (hp : IsSMulRegular A (Fintype.card B : R)) (n : ℕ) :
    GroupH (recursion χ ρ) n ≃ₗ[R] (I → GroupH ρ n) ×
      Slot.Family (groups (reduced (Fintype.card B : R) ρ)) 2 (n+1) := by
  cases n with
  | zero =>
    let := Slot.empty (show 1 < 2 by decide)
    exact (degreeZero χ ρ hp).trans LinearEquiv.prodUnique.symm
  | succ n => exact positive χ ρ s hs hp n

end Line

end
end CommutingLifts.LieVertices.Higher
