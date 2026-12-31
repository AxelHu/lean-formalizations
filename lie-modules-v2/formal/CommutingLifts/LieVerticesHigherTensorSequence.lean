module

public import CommutingLifts.LieVerticesHigherAugTensor

/-!
# From actual finite coset tensors to the derived computation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Line

variable {R G B A I L : Type} [CommRing R] [Group G] [CommGroup B]
    [AddCommGroup A] [Module R A] [AddCommGroup L] [Module R L]
    [Fintype B] [Fintype I] (u : Option I → G →* B)
    (ρ : Rep R G A) (κ : Rep R (G × B) L)

/-- The literal coefficient short exact sequence, using graph complements,
coset permutation lattices, tensor products and the tensor augmentations. -/
structure TensorSequence where
  i : L →ₗ[R] ((j : Option I) → Summand R A (u j))
  injective : Function.Injective i
  equivariant : ∀ g x j, i (κ g x) j = summand (u j) ρ g (i x j)
  exact : ∀ y, (∑ j, tensorAug R A (u j) (y j)) = 0 ↔ ∃ x, i x = y

namespace TensorSequence

variable {u ρ κ} (e : TensorSequence u ρ κ)

def sequence : Line.Sequence u ρ κ := by
  let c := LinearEquiv.piCongrRight fun j => coordinates R A (u j)
  refine {
    i := c.toLinearMap.comp e.i
    injective := c.injective.comp e.injective
    equivariant := ?_
    exact := ?_ }
  · intro g x
    funext j b
    change coordinates R A (u j) (e.i (κ g x) j) b =
      ρ g.1 (coordinates R A (u j) (e.i x j) (b * label (u j) g))
    rw [e.equivariant,coordinates_move]
  intro z
  obtain ⟨y,rfl⟩ := c.surjective z
  have he : aug R I B A (c y) = ∑ j, tensorAug R A (u j) (y j) :=
    sum_congr rfl fun j _ => (tensor_augmentation (u j) (y j)).symm
  rw [he,e.exact]
  exact exists_congr fun _ => c.injective.eq_iff.symm

end TensorSequence

end Line

end
end CommutingLifts.LieVertices.Higher
