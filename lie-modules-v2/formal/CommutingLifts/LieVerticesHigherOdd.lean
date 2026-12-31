module

public import CommutingLifts.LieVerticesHigherWindowIso

/-!
# Successive scalar fibres in odd cyclic rows
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

namespace Tensor

variable (C : Model R G)

variable (ρ : Rep R G A) (p : R)

/-- The first two rows form a scalar fibre. Dropping both rows starts
another copy of the same odd-row complex two degrees earlier. -/
def splitOdd (n : ℕ) :
    (window C (scalar ρ p) (n+1) true).H ≃ₗ[R]
      ((C.adjacent ρ n).scalar p).fibre.H × (prior C (scalar ρ p) n true).H :=
  (windowIso (X := window C (scalar ρ p) (n+1) true)
      (Y := ((C.adjacent ρ n).scalar p).fibre.prod (prior C (scalar ρ p) n true))
      (pieces C n) (pieces C (n+1)) (pieces C (n+2))
      (pieces_step C ρ p n) (pieces_step C ρ p (n+1))).trans (Window.prodIso _ _)

def priorZero :
    (prior C (scalar ρ p) 0 true).H ≃ₗ[R] (Empty → R) := by
  apply (prior C (scalar ρ p) 0 true).compare 0
  · intro x
    exact ⟨0,funext fun i => nomatch i⟩
  intro x
  exact ⟨fun _ => ⟨0,(empty x.val).symm⟩,fun _ => rfl⟩

end Tensor

end
end CommutingLifts.LieVertices.Higher
