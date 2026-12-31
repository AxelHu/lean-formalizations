module
public import CommutingLifts.LieVerticesPlaceTranspose
public import CommutingLifts.LieVerticesPlaceCyclotomic

/-!
# Right modules, their left duals and the transpose on every group-ring element.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Dynkin Smith MulOpposite CycleCount
open scoped Matrix
namespace RightAction

variable {G V X R : Type} [Group G] [CommRing R] [AddCommGroup V] [Module R V]
    (σ : Representation R Gᵐᵒᵖ V)

def acting : A R G →ₗ[R] Module.End R V :=
  (MonoidAlgebra.basis G R).constr R (fun g => σ (op g))

theorem acting_of (g : G) : acting σ (MonoidAlgebra.of R G g) = σ (op g) :=
  Basis.constr_basis _ _ _ _

def left : Representation R G (Dual R V) where
  toFun g := (σ (op g)).dualMap
  map_one' := by
    rw [op_one,map_one]
    rfl
  map_mul' g h := by
    rw [op_mul,map_mul]
    rfl

theorem dual (w : A R G) :
    (left σ).asAlgebraHom w = (acting σ w).dualMap := by
  induction w using MonoidAlgebra.induction_on with
  | of g => rw [acting_of,Representation.asAlgebraHom_of]; rfl
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy]
    ext φ v
    simp
  | smul r x hx =>
    rw [map_smul,map_smul,hx]
    ext φ v
    simp

variable [Fintype X] [DecidableEq X] (a : Basis X R V)

theorem transpose (w : A R G) :
    LinearMap.toMatrix a.dualBasis a.dualBasis ((left σ).asAlgebraHom w) =
      (LinearMap.toMatrix a a (acting σ w))ᵀ := by
  rw [dual]
  ext i j
  rw [LinearMap.toMatrix_apply,Matrix.transpose_apply,LinearMap.toMatrix_apply,
    Basis.dualBasis_repr,LinearMap.dualMap_apply,Basis.dualBasis_apply]

end RightAction

end LieVertices

end
end CommutingLifts
