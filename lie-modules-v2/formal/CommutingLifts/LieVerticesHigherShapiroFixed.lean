module

public import CommutingLifts.LieVerticesHigherShapiroSequence

/-!
# Evaluation identifies invariant vectors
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

def constant (x : A) (hx : Fixed ρ x) : induced ρ :=
  ⟨fun _ => x,fun h _ => (hx h).symm⟩

theorem evaluate {x : induced ρ} (hx : Fixed (act ρ) x) (g : G) :
    x.val g = atOne ρ x := by
  have he : x.val (1*g) = atOne ρ x := congrArg (atOne ρ) (hx g)
  rwa [one_mul] at he

theorem evaluate_fixed {x : induced ρ} (hx : Fixed (act ρ) x) :
    Fixed ρ (atOne ρ x) := by
  intro h
  exact (x.property h 1).symm.trans (evaluate ρ hx _)

def zero : GroupH (act ρ) 0 ≃ₗ[R] GroupH ρ 0 := by
  let f := atOne ρ
  let F : fixedSub (act ρ) →ₗ[R] fixedSub ρ :=
    (f.comp (fixedSub (act ρ)).subtype).codRestrict _ fun x =>
      (fixed_mem _ _).mpr (evaluate_fixed ρ ((fixed_mem _ _).mp x.property))
  have hi : Function.Injective F := by
    intro x y h
    refine Subtype.ext (Subtype.ext ?_)
    funext g
    exact (evaluate ρ ((fixed_mem _ _).mp x.property) g).trans
      ((congrArg Subtype.val h).trans
        (evaluate ρ ((fixed_mem _ _).mp y.property) g).symm)
  have hs : Function.Surjective F := by
    intro y
    exact ⟨⟨constant ρ y.val ((fixed_mem _ _).mp y.property),
      (fixed_mem _ _).mpr (fun _ => rfl)⟩,rfl⟩
  exact (fixedIso _).trans ((LinearEquiv.ofBijective F ⟨hi,hs⟩).trans (fixedIso _).symm)

end Shapiro

end
end CommutingLifts.LieVertices.Higher
