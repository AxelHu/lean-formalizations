module

public import CommutingLifts.LieVerticesHigherPositive

/-!
# The degree-zero term and coefficient isomorphisms
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

def fixedSub (ρ : Rep R G A) : Submodule R A := LinearMap.ker (test ρ)

theorem fixed_mem (ρ : Rep R G A) (x : A) : x ∈ fixedSub ρ ↔ Fixed ρ x := test_zero _ _

def fixedIso (ρ : Rep R G A) : GroupH ρ 0 ≃ₗ[R] fixedSub ρ := by
  refine ((Standard.model R G).degreeZero ρ).symm.trans
    ((fixedWindow ρ).compare LinearMap.id Function.surjective_id ?_)
  intro x
  constructor
  · intro h
    exact ⟨0,(congrArg Subtype.val h).symm⟩
  rintro ⟨y,hy⟩
  exact Subtype.ext hy.symm

def groupIso {ρ : Rep R G A} {σ : Rep R G M}
    (e : A ≃ₗ[R] M) (he : Equivariant ρ σ e.toLinearMap) (n : ℕ) :
    GroupH ρ n ≃ₗ[R] GroupH σ n :=
  let C := Standard.model R G
  windowIso (X := C.window ρ n) (Y := C.window σ n)
    (LinearEquiv.piCongrRight fun _ : C.idx n => e)
    (LinearEquiv.piCongrRight fun _ : C.idx (n+1) => e)
    (LinearEquiv.piCongrRight fun _ : C.idx (n+2) => e)
    (fun x => (C.natural _ _ _ he _ x).symm)
    (fun x => (C.natural _ _ _ he _ x).symm)

end
end CommutingLifts.LieVertices.Higher
