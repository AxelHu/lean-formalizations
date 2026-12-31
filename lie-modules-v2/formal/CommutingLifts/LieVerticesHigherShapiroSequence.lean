module

public import CommutingLifts.LieVerticesHigherFirst
public import CommutingLifts.LieVerticesHigherCosyzygy

/-!
# The coinduced acyclic sequence for a subgroup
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

def rightCosets (P : Subgroup G) : ((G ⧸ P) × P) ≃ G :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.inv P)).trans
    ((decompose P).trans (Equiv.inv G))

theorem right_apply (q : G ⧸ P) (h : P) :
    rightCosets P (q,h) = h.val * (rep q)⁻¹ := by
  change (rep q * h.val⁻¹)⁻¹ = _
  rw [mul_inv_rev,inv_inv]

def lift (y : induced (shift ρ)) (g : G) : A :=
  let q := (rightCosets P).symm g
  extend R (y.val (rep q.1)⁻¹) q.2

theorem slice_lift (y : induced (shift ρ)) (q : G ⧸ P) :
    slice R P (rep q)⁻¹ (lift ρ y) = extend R (y.val (rep q)⁻¹) := by
  funext h
  change lift ρ y (h.val * (rep q)⁻¹) = _
  rw [← right_apply,lift]
  simp only [Equiv.symm_apply_apply]

theorem project_onto : Function.Surjective (project ρ) := by
  intro y
  refine ⟨lift ρ y,Subtype.ext ?_⟩
  funext g
  obtain ⟨⟨q,h⟩,rfl⟩ := (rightCosets P).surjective g
  rw [right_apply,(project ρ (lift ρ y)).property h _,y.property h _]
  exact congrArg (shift ρ h)
    ((congrArg (erase ρ) (slice_lift ρ y q)).trans (erase_extend ρ _))

def sequence : AcyclicSequence (Standard.model R G)
    (act ρ) (coind R G A) (act (shift ρ)) where
  i := (induced ρ).subtype
  f := project ρ
  hi := fun _ _ => rfl
  hf := project_move ρ
  injective := Subtype.val_injective
  surjective := project_onto ρ
  exact := project_exact ρ
  acyclic := Standard.resolves R G A

end Shapiro

end
end CommutingLifts.LieVertices.Higher
