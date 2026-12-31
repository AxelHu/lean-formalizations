module
public import CommutingLifts.LieVerticesSpreadSpan
public import CommutingLifts.LieVerticesNormChangeExtend

/-!
# The affine homology commutes with extension from integers and prime-local integers.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Relative Relative.Affine
namespace Source.Elementary

variable {G : Type} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime] (h : Elementary G p)
    (R : Type) [CommRing R] [Nontrivial R]

theorem affine_base : IsBaseChange R (h.reduceMap R) := by
  let := h.abelian
  let := h.vector
  exact Spread.base_rank (Affine.spans p R (Additive G))
    ((frame_rank ℤ (coordinates p (Additive G))).trans
      (frame_rank R (coordinates p (Additive G))).symm)

variable [Algebra (Zp p) R]

omit [Nontrivial R] in
def extend : h.lattice (Zp p) →ₗ[Zp p] h.lattice R :=
  letI := h.localized
  NormChange.extend p (h.reduceMap (Zp p)) (h.reduceMap R)

theorem extend_base : IsBaseChange (R := Zp p) R (h.extend R) := by
  let := h.localized
  exact NormChange.extend_base p (h.reduceMap (Zp p)) (h.affine_base R)

omit [Nontrivial R] in
theorem extend_move (g : G) (x : h.lattice (Zp p)) :
    h.extend R (h.translation (Zp p) g x) = h.translation R g (h.extend R x) := by
  let := h.localized
  exact NormChange.extend_move p (h.reduceMap (Zp p)) (h.reduceMap R)
    (h.local_move (Zp p)) (h.local_move R) g x

end Source.Elementary

end LieVertices

end
end CommutingLifts
