module

public import CommutingLifts.LieVerticesHigherAffine

/-!
# The two geometric steps using untwisted affine-group modules only
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Ladder

variable {R B A : Type} [CommRing R] [CommGroup B] [Fintype B]
    [AddCommGroup A] [Module R A]

/-- A rank-one source exhibited as the ordinary left-translation
augmentation lattice. The group is relabelled by inversion. -/
def ofAugmentation {ρ : Rep R B A} (i : A →ₗ[R] (B → R)) (hi : Function.Injective i)
    (move : ∀ g x b, i (ρ g x) b = i x (g⁻¹ * b))
    (exact : ∀ y : B → R, (∑ b, y b) = 0 ↔ ∃ x, i x = y) :
    Ladder R B ρ 0 := by
  let j : A →ₗ[R] Character.kernel R B :=
    i.codRestrict _ fun x => (exact (i x)).mpr ⟨x,rfl⟩
  let e := LinearEquiv.ofBijective j
    ⟨fun _ _ h => hi (congrArg Subtype.val h),by
      intro y
      obtain ⟨x,hx⟩ := (exact y.val).mp y.property
      exact ⟨x,Subtype.ext hx⟩⟩
  refine .change .line ⟨MulEquiv.inv B,e.symm,?_⟩
  intro g z
  apply e.injective
  change e (e.symm (plainSource R B g z)) = e (ρ g⁻¹ (e.symm z))
  rw [e.apply_symm_apply]
  apply Subtype.ext
  funext b
  change (1 : R) * z.val (b*g) = i (ρ g⁻¹ (e.symm z)) b
  rw [move,inv_inv,one_mul,mul_comm b g]
  exact congrFun (congrArg Subtype.val (e.apply_symm_apply z).symm) (g*b)

open Line

/-- At a higher rank use the actual affine representation,
a complete list of subgroups complementing the given line, and the ordinary
coefficient sequence with tensor augmentations. This supplies covariance
and the number of summands, even when treating nontrivial characters. -/
def ofAffine {G : Type} [CommGroup G] {a : ℕ} {ρ : Rep R G A}
    (d : Ladder R B ρ a) (s : B) (hs : Generates s)
    {I L : Type} [Fintype I] [AddCommGroup L] [Module R L]
    (κ : Rep R (Affine.normalizer (G × B)) L)
    (u : Option I ≃ Complements G B)
    (e : TensorSequence (fun i => slope (u i)) ρ (κ.comp (Affine.translation (G × B)))) :
    Ladder R B (κ.comp (Affine.translation (G × B))) (a+1) :=
  d.ofTensors s hs u e (Affine.covariant κ)

end Ladder

end
end CommutingLifts.LieVertices.Higher
