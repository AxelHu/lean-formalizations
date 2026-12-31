module

public import CommutingLifts.LieVerticesLocalSplitGroupAlgebra

/-!
# The local alternative excludes all nontrivial module splittings
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

open Actual

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    (ρ : Representation R G A)

theorem local_ring [Nontrivial A] (h : Local ρ) :
    IsLocalRing (Module.End (MonoidAlgebra R G) ρ.asModule) := by
  let : Nontrivial ρ.asModule := ‹Nontrivial A›
  exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self (alternative ρ h)

theorem indecomposable [Nontrivial A] (h : Local ρ) :
    Indecomposable (MonoidAlgebra R G) ρ.asModule := by
  refine ⟨‹Nontrivial A›,?_⟩
  rw [Actual.split_iff]
  rintro ⟨u,hu,h0,h1⟩
  rcases alternative ρ h u with hp | hp
  · exact h1 (hp.mul_right_cancel (hu.eq.trans (one_mul u).symm))
  apply h0
  apply hp.mul_left_cancel
  rw [sub_mul,one_mul,hu.eq,sub_self,mul_zero]

end
end CommutingLifts.LieVertices.LocalSplit
