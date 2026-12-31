module

public import CommutingLifts.LieVerticesAffineRegularUpper
public import CommutingLifts.LieVerticesAffineRegularOrbitBase

/-!
# Integral regularity of the affine homology tensor the building cohomology
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module
open scoped TensorProduct Relative.Affine Flags.Symmetry Flags.Partition.Normal

namespace Elementary

variable {G : Type} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
    (h : Source.Elementary G p) (K : Type) [Field K]

/-- In the cochain model the regular basis can be taken to be the
specialization of one and the same integral orbit. -/
def integralUpper : OrbitBasis (upper h K) :=
  (integralBasis h K).tensor _ _ (LinearEquiv.refl K _) (change h K)
    (fun _ _ => rfl) (change_move h K)

theorem integralUpper_same (g : MulAut G) :
    TensorProduct.congr (LinearEquiv.refl K (h.lattice K)) (change h K)
      ((integralUpper h K).basis g) = castTensor h K ((regular h ℤ).basis g) := by
  rw [← integral_same]
  apply (integralBasis h K).regular.injective
  exact ((integralUpper h K).regular_basis g).trans ((integralBasis h K).regular_basis g).symm

theorem integralUpper_move (g : MulAut G) (x : h.lattice K ⊗[K] Flags.Partition.Building K G) :
    (integralUpper h K).regular (upper h K g x) =
      Representation.leftRegular K (MulAut G) g ((integralUpper h K).regular x) :=
  (integralUpper h K).intertwine g x

theorem integralUpper_orbit (g k : MulAut G) :
    upper h K g ((integralUpper h K).basis k) = (integralUpper h K).basis (g*k) :=
  (integralUpper h K).action g k

end Elementary

end
end CommutingLifts.LieVertices.AffineRegular
