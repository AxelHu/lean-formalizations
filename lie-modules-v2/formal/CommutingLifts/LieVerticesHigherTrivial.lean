module

public import CommutingLifts.LieVerticesHigherFamilies

/-!
# Base of the untwisted induction and vanishing for trivial groups
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

theorem acyclic_trivial [Subsingleton G] (ρ : Rep R G A) : (Standard.model R G).acyclic ρ := by
  apply Standard.exact_positive
  refine ⟨unit R G A,?_,insert_one ρ⟩
  intro g x
  rw [Subsingleton.elim g 1,map_one,map_one,one_apply_eq_self,one_apply_eq_self]

def acyclicIso {C : Model R G} (ρ : Rep R G A) (h : C.acyclic ρ) (n : ℕ) :
    C.H ρ (n+1) ≃ₗ[R] (Empty → R) := by
  apply (C.window ρ (n+1)).compare 0
  · intro x
    exact ⟨0,funext fun i => nomatch i⟩
  intro x
  exact ⟨fun _ => h n x.val x.property,fun _ => rfl⟩

def trivialZero [Subsingleton G] (ρ : Rep R G A) : GroupH ρ 0 ≃ₗ[R] A :=
  (fixedIso ρ).trans (LinearEquiv.ofBijective (fixedSub ρ).subtype
    ⟨Subtype.val_injective,fun x => ⟨⟨x,(fixed_mem ρ x).mpr (fun g => by
      rw [Subsingleton.elim g 1,map_one,one_apply_eq_self])⟩,rfl⟩⟩)

namespace Series

variable [Subsingleton G]

def base (ρ : Rep R G R) (p : ℕ) (q : R) : Plain ρ p 0 q where
  f := fun _ => 0
  g := fun _ => 0
  profile := {
    zero := (trivialZero ρ).trans (LinearEquiv.funUnique (Fin 1) R R).symm
    positive := fun n => (acyclicIso ρ (acyclic_trivial ρ) n).trans (Powers.none _ _).symm }
  first := by rw [gen_empty,mul_zero,zero_add,P_zero]; simp
  second := by rw [gen_empty,mul_zero]

end Series

end
end CommutingLifts.LieVertices.Higher
