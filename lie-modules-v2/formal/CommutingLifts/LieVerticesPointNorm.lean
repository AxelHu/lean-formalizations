module
public import CommutingLifts.LieVerticesPointBoundary

/-!
# The group norm vanishes on cohomology by the point-deletion boundary
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags.Ranked
open scoped Symmetry
variable {D G : Type} [Lattice D] [BoundedOrder D] [Group G] [Symmetry G D]
  {r : D → ℕ} {x y z : Full D} {i j : D}

namespace PointAction
open Cut
variable (t : PointAction G r) [Fintype G] [Fintype D] (K : Type) [Field K]

include t in
theorem norm_zero (a : Rule (⊥ : D) ⊤) (ha : a.Single (r ⊤)) :
    (∑ g : G, outer (d := Symmetry.mat D K) (Symmetry.matrix (G := G) K)
      (square K _ _) g) = 0 := by
  apply test t.strict K a ha
  intro x hx
  rw [LinearMap.sum_apply]
  simp only [act K t.strict _ x hx]
  rw [← map_sum (q K)]
  apply (Retraction.kernel_mk _).mpr
  refine ⟨faceValue K G r x,?_⟩
  rw [t.boundary K hx]
  rw [Submodule.coe_sum]
  rfl

end PointAction
end Flags.Ranked

end LieVertices

end
end CommutingLifts
