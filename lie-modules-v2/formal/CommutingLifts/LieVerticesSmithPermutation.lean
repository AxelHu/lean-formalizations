module

public import CommutingLifts.LieVerticesSmithRegularRead
public import CommutingLifts.LieVerticesSmithDescent

/-!
# Unsigned images on arbitrary permutation modules

The image consists exactly of functions whose regular families
take values in the left ideal, provided stabilizer norms cover
its invariants. Consequently integral saturation passes from the
regular lattice to every permutation lattice.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra Signs Dynkin

variable {G X : Type} [Group G] [Fintype G] [MulAction G X]
    {w : A ℤ G}

theorem equivariant_lift (h : Covered (action w)) (v : X → ideal w)
    (hv : ∀ (g : G) (x : X), v (g • x) = action w g (v x)) :
    ∃ y : X → A ℤ G, (∀ (g : G) (x : X), y (g • x) = regular ℤ G g (y x)) ∧
      ∀ x, y x * w = (v x).val := by
  obtain ⟨u,hu⟩ := family_lift _ h v hv
  choose a ha using fun x => (u x).property
  refine ⟨familyTrace (regular ℤ G) a,family_move _ _,?_⟩
  intro x
  rw [← hu]
  change right w (∑ g : G, regular ℤ G g (a (g⁻¹ • x))) =
    (ideal w).subtype (∑ g : G, action w g (u (g⁻¹ • x)))
  rw [map_sum,map_sum]
  exact sum_congr rfl fun g _ => by rw [right_commutes,ha]; rfl

theorem permutation_image (h : Covered (action w)) (v : X → ℤ) :
    v ∈ ((plain G X).pull ℤ w).range ↔ ∀ x, readAt G x v ∈ ideal w := by
  constructor
  · rintro ⟨z,rfl⟩ x
    exact ⟨_,(read_pull G z x w).symm⟩
  · intro hv
    let u : X → ideal w := fun x => ⟨_,hv x⟩
    obtain ⟨y,hy,he⟩ := equivariant_lift h u (fun g x => Subtype.ext (read_move G v g x))
    refine ⟨fun x => (y x).coeff 1,read_injective G ?_⟩
    intro x
    rw [read_pull,evaluate G y hy]
    exact he x

theorem permutation_saturated (X : Type) [MulAction G X] (hs : Saturated (ideal w))
    (h : Covered (action w)) : Saturated ((plain G X).pull ℤ w).range := by
  rw [saturated_iff]
  intro v d hd hv
  rw [permutation_image h] at hv ⊢
  intro x
  apply (saturated_iff.mp hs) _ d hd
  rw [← map_smul]
  exact hv x

theorem lie_permutation (X : Type) {n : ℕ} [MulAction (Sn n) X] (hn : 1 ≤ n)
    (h : LocalPowers (lieRep ℤ n)) :
    Saturated ((plain (Sn n) X).pull ℤ (element ℤ n)).range :=
  permutation_saturated X (lattice_saturated hn) (covers _ h)

end
end CommutingLifts.LieVertices.Smith
