module

public import CommutingLifts.LieVerticesHigherReplacement

/-!
# Split the genuine kernel by a mapping fibre, not by splitting cohomology extensions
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

/-- The only remaining cyclic terms are a two-row scalar fibre and the
smaller odd-start total complex. This is a module isomorphism. -/
def splitFibre (hc : C.Resolves) (n : ℕ) :
    GroupH (recursion χ ρ) (n+1) ≃ₗ[R]
      ((C.adjacent ρ n).scalar (Fintype.card B : R)).fibre.H ×
        ((I → C.H ρ (n+1)) × (prior C (scalar ρ (Fintype.card B : R)) n true).H) := by
  let f := projection χ ρ C s hs n
  let e := replacement χ ρ C s hs n
  let z : GroupH (recursion χ ρ) (n+1) ≃ₗ[R] (f.pull e).fibre.H :=
    (tensorIso C hc s hs _ _).symm.trans ((kernelIso χ ρ C s hs n).trans
      ((f.kernelIso (onto C n) (lift χ ρ C s hs n)).trans
        (f.replace e (earlier χ ρ C s hs n)).symm))
  unfold f e at z
  rw [pull_row] at z
  exact z.trans (((C.adjacent ρ n).scalar (Fintype.card B : R)).rowIso I
    (prior C (scalar ρ (Fintype.card B : R)) n true))

end Line

end
end CommutingLifts.LieVertices.Higher
