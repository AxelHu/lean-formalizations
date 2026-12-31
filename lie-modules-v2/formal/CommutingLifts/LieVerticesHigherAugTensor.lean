module

public import CommutingLifts.LieVerticesHigherPermutationTensor

/-!
# The augmentation tensored with the identity is ordinary summation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Line

variable {G B : Type} [Group G] [CommGroup B]

open TensorProduct

variable {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (φ : G →* B) (ρ : Rep R G A)

variable [Fintype B]

def permutationAug (R : Type) [CommRing R] (φ : G →* B) : (Cosets φ → R) →ₗ[R] R := by
  letI := finiteCosets φ
  exact {
    toFun := fun x => ∑ q, x q
    map_add' := fun _ _ => sum_add_distrib
    map_smul' := fun _ _ => by simp [mul_sum] }

def tensorAug (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (φ : G →* B) :
    Summand R A φ →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap.comp
    (TensorProduct.map (permutationAug R φ) (LinearMap.id : A →ₗ[R] A))

theorem tensor_augmentation (v : Summand R A φ) :
    tensorAug R A φ v = ∑ b, coordinates R A φ v b := by
  induction v using TensorProduct.inductionOn with
  | tmul f x =>
    let := finiteCosets φ
    change (∑ q, f q) • x = ∑ b, f (coord φ b) • x
    rw [← Equiv.sum_comp (coord φ) f,sum_smul]
  | add v w hv hw => rw [map_add,hv,hw,map_add]; simp only [Pi.add_apply,sum_add_distrib]

end Line

end
end CommutingLifts.LieVertices.Higher
