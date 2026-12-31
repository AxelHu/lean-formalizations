module

public import CommutingLifts.LieVerticesHigherConstantTerm

/-!
# The free rank-zero source and the first cohomology of the positive-rank sources
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]
    {B : Type} [CommGroup B] [Fintype B]

namespace Listed

variable [IsDomain R] [IsPrincipalIdealRing R] {ρ : Rep R G A} {a : ℕ}
    (d : Listed B ρ a)

def first_iso (s : B) (hs : Generates s) (hr : (Fintype.card B : R) ≠ 0) :
    GroupH ρ 1 ≃ₗ[R] (Fin (Series.count (Fintype.card B) a) →
      Reduction (Fintype.card B : R) R) := by
  apply Classical.choice
  cases d with
  | zero e =>
    rw [show Series.count (Fintype.card B) 0 = 0 by simp [Series.count]]
    exact ⟨(acyclicIso ρ (acyclic_trivial ρ) 0).trans (LinearEquiv.ofSubsingleton _ _)⟩
  | positive l e =>
    exact ⟨(e.iso 1).symm.trans (Series.first_iso (l.plain s hs hr))⟩

end Listed

end
end CommutingLifts.LieVertices.Higher
