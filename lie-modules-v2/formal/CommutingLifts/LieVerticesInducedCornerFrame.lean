module

public import CommutingLifts.LieVerticesInducedCornerData

/-!
# Regular coordinates on the summand and their tensor contractions
-/

@[expose] public section

namespace CommutingLifts.LieVertices.InducedCorner
noncomputable section

open Module Actual
open scoped TensorProduct
open scoped Classical

namespace Data

variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    (A : Data K P H S D T)

/-- Apply one coordinate of the split embedding to the second tensor factor. -/
def contract (d : D) : S ⊗[K] T →ₗ[K] S :=
  (TensorProduct.rid K S).toLinearMap.comp
    (TensorProduct.map LinearMap.id ((LinearMap.proj d).comp A.i))

theorem contract_pure (d : D) (s : S) (t : T) :
    A.contract d (s ⊗ₜ[K] t) = A.i t d • s := by
  simp only [contract, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]

theorem contract_move (h : H) (d : D) (u : S ⊗[K] T) :
    A.contract d (A.tensorRep h u) = A.σ h (A.contract ((A.π h)⁻¹ * d) u) := by
  induction u using TensorProduct.inductionOn with
  | tmul s t =>
    rw [A.tensorRep_pure, A.contract_pure, A.move_i, A.contract_pure, map_smul]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]

theorem contract_inclusion (p : P) (u : S ⊗[K] T) :
    A.contract 1 (A.tensorRep (Subgroup.inclusion A.le p) u) =
      MonoidAlgebra.of K P p • A.contract 1 u := by
  rw [A.contract_move, A.map_inclusion, inv_one, one_mul, A.extendsP]

theorem contract_lift (d : D) (u : S ⊗[K] T) :
    A.σ (A.l d) (A.contract 1 (A.tensorRep (A.l d)⁻¹ u)) = A.contract d u := by
  rw [A.contract_move, map_inv A.π, inv_inv, A.lift_eq, mul_one, A.sigma_cancel]

variable [DecidableEq D]

/-- Image of the delta function at d under the retraction from the regular representation. -/
def atom (d : D) : T := A.j (Pi.single d 1)

def coeff (d : D) : K := A.i (A.atom d) 1

theorem atom_move (c d : D) : A.τ c (A.atom d) = A.atom (c * d) := by
  rw [atom, atom, ← A.move_j]
  congr 1
  funext x
  simp only [Pi.single_apply, inv_mul_eq_iff_eq_mul]

variable [Fintype D]

/-- The delta images and regular coordinates give the identity even in modular characteristic. -/
theorem resolve (t : T) : ∑ d, A.i t d • A.atom d = t := by
  have h : ∑ d, A.i t d • (Pi.single d 1 : D → K) = A.i t := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [atom, ← A.j.map_smul, ← map_sum, h, A.split]

theorem tensor_resolve (u : S ⊗[K] T) :
    ∑ d, A.contract d u ⊗ₜ[K] A.atom d = u := by
  induction u using TensorProduct.inductionOn with
  | tmul s t =>
    simp only [A.contract_pure, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, A.resolve]
  | add u v hu hv =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hu, hv]

end Data

end
end CommutingLifts.LieVertices.InducedCorner
