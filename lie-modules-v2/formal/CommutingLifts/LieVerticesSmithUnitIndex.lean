module

public import CommutingLifts.LieVerticesSmithFactor

/-!
# Two directions of factorization for a basis permuted on restriction

The controlling subgroup only needs to have invertible index.
Neither a permutation basis for the whole group nor a separate
hypothesis on the dual is required.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Norms

variable {R G M U X : Type} [CommRing R] [Group G] [Fintype G] [AddCommGroup M]
    [Module R M] [AddCommGroup U] [Module R U] (ρ : Representation R G M)
    (σ : Representation R G U) (P : Subgroup G)

theorem rankperm_of_basis [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    [Module.Free R M] [Module.Finite R M] [MulAction P X] [Fintype X]
    (b : Basis X R U) (hb : ∀ (g : P) (x : X), σ g.val (b x) = b (g • x))
    (hi : IsUnit (P.index : R)) (h : Covered (sub ρ P)) :
    Factors ρ σ ∧ Factors σ ρ :=
  ⟨factors_of_trace ρ σ b (transfer_to ρ σ P b hb hi h),
   factors_of_trace σ ρ (Free.chooseBasis R M) (transfer_from ρ σ P b hb hi h)⟩

end
end CommutingLifts.LieVertices.Smith
