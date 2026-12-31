module

public import CommutingLifts.LieVerticesIndFixedRetract
public import CommutingLifts.LieVerticesLocalSplitSummand

/-!
# Selecting quotient terms across a split inclusion
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

open LocalSplit

variable {R T I A B : Type} [CommRing R] [Group T]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Fintype I]
    {ρ : Representation R T A} {σ : Representation R T B}
    {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {V : I → Subgroup T} {τ : ∀ i, Representation R (V i) (M i)}
    {m : I → ℕ}

/-- The exchange lemma selects a subset of the actual induced copies.
There is no decomposition hypothesis on the retract. -/
theorem Retract.select (U : Retract ρ σ) (D : Higher.InducedCopies σ τ m)
    (h : ∀ i, Local (act (τ i))) :
    ∃ J : Finset ((i : I) × Fin (m i)),
      Nonempty (Higher.Components ρ (fun j : J => act (τ j.val.1))) :=
  LocalSplit.summand D U.ins U.ret U.hi U.hr U.hs (fun j => h j.1)

end
end CommutingLifts.LieVertices.IndFixed
