module

public import CommutingLifts.LieVerticesHigherCharacterGroups
public import CommutingLifts.LieVerticesHigherGauge

/-!
# The cyclic augmentation twist as a first syzygy
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R B : Type} [CommRing R] [IsDomain R] [Group B] [Fintype B]

namespace Character

variable (χ : B →* Rˣ) (s : B)

variable (hn : χ s ≠ 1)

def shiftIso (n : ℕ) : GroupH (source χ) (n+1) ≃ₗ[R] GroupH (line χ) n :=
  (Standard.model R B).shiftIso (coind R B R) (line χ) (weighted χ) (weighted_move χ)
    (Standard.resolves R B R) (fun _ h => kills_constants χ s hn h)
    (weighted_onto χ) (source χ) (send χ) (send_inj χ) (send_move χ) (send_exact χ) n

omit [IsDomain R] in
theorem fixed_send (x : fixedSub (source χ)) :
    send χ x.val = diag R B (send χ x.val 1) := by
  apply fixed_coind.mp
  intro g
  rw [← send_move χ, (fixed_mem _ _).mp x.property g]

def zeroIso : GroupH (source χ) 0 ≃ₗ[R] R := by
  let f : fixedSub (source χ) →ₗ[R] R :=
    (LinearMap.proj 1).comp ((send χ).comp (fixedSub (source χ)).subtype)
  refine (fixedIso _).trans (LinearEquiv.ofBijective f ⟨?_,?_⟩)
  · intro x y h
    apply Subtype.ext
    apply send_inj χ
    exact (fixed_send χ x).trans
      ((congrArg (diag R B) h).trans (fixed_send χ y).symm)
  intro r
  obtain ⟨v,hv⟩ := (send_exact χ (diag R B r)).mp
    (kills_constants χ s hn (fun g => rfl))
  have h : Fixed (source χ) v := by
    intro g
    apply send_inj χ
    rw [send_move χ,hv]
    rfl
  exact ⟨⟨v,(fixed_mem _ _).mpr h⟩,congrFun hv 1⟩

end Character

end
end CommutingLifts.LieVertices.Higher
