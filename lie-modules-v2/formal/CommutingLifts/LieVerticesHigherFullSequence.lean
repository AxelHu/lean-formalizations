module

public import CommutingLifts.LieVerticesHigherTensorSequence

/-!
# The full coset-tensor line sequence as a step of the all-character theorem
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Line

variable {R G B A I : Type} [CommRing R] [Group G] [CommGroup B]
    [AddCommGroup A] [Module R A] [Fintype B] [Fintype I]

theorem tensor_onto (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (u : Option I → G →* B) :
    Function.Surjective (fun y : (j : Option I) → Summand R A (u j) =>
      ∑ j, tensorAug R A (u j) (y j)) := by
  intro x
  obtain ⟨z,hz⟩ := aug_onto (R := R) (I := I) (B := B) x
  let c := LinearEquiv.piCongrRight fun j => coordinates R A (u j)
  obtain ⟨y,rfl⟩ := c.surjective z
  exact ⟨y,(sum_congr rfl fun j _ => tensor_augmentation (u j) (y j)).trans hz⟩

end Line

variable {R G B A : Type} [CommRing R] [CommGroup G] [CommGroup B] [Fintype B]
    [AddCommGroup A] [Module R A]

namespace Ladder

open Line

/-- Starting with the ordinary untwisted lattices, the specified injection
into the full tensor family and covariance of the new source suffice. -/
def ofTensors {a : ℕ} {ρ : Rep R G A} (d : Ladder R B ρ a)
    (s : B) (hs : Generates s)
    {I L : Type} [Fintype I] [AddCommGroup L] [Module R L] {κ : Rep R (G × B) L}
    (u : Option I ≃ Complements G B)
    (e : TensorSequence (fun i => slope (u i)) ρ κ) (hc : Covariant κ) :
    Ladder R B κ (a+1) :=
  d.all s hs (u.trans enumerate.symm) e.sequence hc

end Ladder

end
end CommutingLifts.LieVertices.Higher
