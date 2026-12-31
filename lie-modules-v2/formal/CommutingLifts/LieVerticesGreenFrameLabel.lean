module
public import CommutingLifts.LieVerticesGreenFrameTensor
public import CommutingLifts.LieVerticesProjectiveEmbed
public import CommutingLifts.LieVerticesIdealNorm

/-!
# Rank-one trace certificates from projective embeddings into the group algebra.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
open scoped TensorProduct
namespace Green

variable {K G V L T : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [Group L] [AddCommGroup T] [Module K T] [Fintype G]
    {ρ : Representation K G V}

namespace Frame

open Actual MonoidAlgebra
variable [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]

def regular (i : V →ₗ[MonoidAlgebra K G] MonoidAlgebra K G)
    (r : MonoidAlgebra K G →ₗ[MonoidAlgebra K G] V) (h : ∀ x, r (i x) = x) :
    Frame (act K G V) where
  v := r 1
  f := atOne.comp (i.restrictScalars K)
  full x := by
    calc
      _ = (∑ g : G, g • extractor i (r 1)) x := by
        rw [LinearMap.sum_apply]
        apply sum_congr rfl
        intro g _
        rw [conjugate_apply]
        exact (map_smul (act K G V g) (atOne (i (act K G V g⁻¹ x))) (r 1)).symm
      _ = i x • r 1 := regular_norm i _ _
      _ = x := by rw [← map_smul,smul_eq_mul,mul_one,h]

theorem exists_of_embedding (i : V →ₗ[MonoidAlgebra K G] MonoidAlgebra K G)
    (h : Function.Injective i) (hp : Projective (MonoidAlgebra K G) V) :
    Nonempty (Frame (act K G V)) := by
  obtain ⟨r,hr⟩ := projective_split i h hp
  exact ⟨regular i r hr⟩

end Frame
end Green

end LieVertices

end
end CommutingLifts
