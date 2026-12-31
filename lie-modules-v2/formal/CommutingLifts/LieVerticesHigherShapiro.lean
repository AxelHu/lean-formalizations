module

public import CommutingLifts.LieVerticesHigherShapiroFixed

/-!
# Shapiro in arbitrary degrees by induced cosyzygies
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

namespace Shapiro

open Norms

variable {P : Subgroup G} (ρ : Rep R P A)

theorem first_boundary (x : induced (shift ρ)) (hx : Fixed (act (shift ρ)) x) :
    (∃ t, (sequence ρ).first.u t = x) ↔ ∃ v, delta ρ v = atOne (shift ρ) x := by
  constructor
  · rintro ⟨t,ht⟩
    change project ρ t.val = x at ht
    rw [fixed_coind.mp ((fixed_mem _ _).mp t.property)] at ht
    exact ⟨t.val 1,congrArg (atOne (shift ρ)) ht⟩
  rintro ⟨v,hv⟩
  refine ⟨⟨diag R G v,(fixed_mem _ _).mpr (fun _ => rfl)⟩,?_⟩
  apply Subtype.ext
  funext g
  exact hv.trans (evaluate (shift ρ) hx g).symm

def first : GroupH (act ρ) 1 ≃ₗ[R] GroupH ρ 1 := by
  let W := (sequence ρ).first
  have e : W.H ≃ₗ[R] (oneWindow ρ).H := by
    refine W.byMap (oneWindow ρ) (atOne (shift ρ)) ?_ ?_ ?_
    · intro x hx
      exact (test_zero _ _).mpr (evaluate_fixed _ ((test_zero _ _).mp hx))
    · intro x hx
      refine ⟨constant (shift ρ) x ((test_zero _ _).mp hx),0,?_,?_⟩
      · exact (test_zero _ _).mpr (fun _ => rfl)
      rw [map_zero,add_zero]
      rfl
    intro x hx
    exact (first_boundary ρ x ((test_zero _ _).mp hx)).symm
  exact (sequence ρ).firstIso.trans (e.trans
    ((Standard.model R P).degreeOne ρ (Standard.resolves R P)))

/-- Shapiro for the function model of coinduction. When G is finite
this is the induction model used for the restriction formula. -/
def iso : ∀ n {A : Type} [AddCommGroup A] [Module R A] (ρ : Rep R P A),
    GroupH (act ρ) n ≃ₗ[R] GroupH ρ n
  | 0, _, _, _, ρ => zero ρ
  | 1, _, _, _, ρ => first ρ
  | n+2, _, _, _, ρ => ((sequence ρ).later n).trans
      ((iso (n+1) (shift ρ)).trans
        ((Standard.model R P).stepIso (Standard.resolves R P) ρ n))

end Shapiro

end
end CommutingLifts.LieVertices.Higher
