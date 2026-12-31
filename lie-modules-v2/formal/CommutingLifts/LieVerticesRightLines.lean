module
public import CommutingLifts.LieVerticesRightTranspose

/-!
# Reversing a cycle on the dual basis preserves the coefficient of the first return.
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
    (σ : Representation R Gᵐᵒᵖ V) [MulAction G X]

/-- The right action of g on indices is the left action of its inverse. -/
structure Lines (X : Type) [MulAction G X] where
  a : Basis X R V
  c : G → X → Rˣ
  move : ∀ g x, σ (op g) (a x) = (c g x : R) • a (g⁻¹ • x)

variable {σ} [Fintype X] (d : Lines σ X)

def lines : Monomial (left σ) X where
  basis := d.a.dualBasis
  c g x := d.c g (g • x)
  move g x := by
    apply d.a.ext
    intro y
    change d.a.dualBasis x (σ (op g) (d.a y)) = _
    rw [d.move,map_smul,LinearMap.smul_apply,Basis.dualBasis_apply,Basis.dualBasis_apply,
      Basis.repr_self_apply,Basis.repr_self_apply]
    by_cases hy : y = g • x
    · subst y
      simp
    · have he : g⁻¹ • y ≠ x := fun e => hy ((smul_inv_smul g y).symm.trans
        (congrArg (fun t => g • t) e))
      simp [he,hy]

variable {n : ℕ} [MulAction (Sn n) X] {τ : Representation R (Sn n)ᵐᵒᵖ V}
    (u : Lines τ X)

theorem returned (o : Orbit n X) :
    weight (lines u) o = u.c (cycle n n ^ len o) o.out := by
  change u.c _ (cycle n n ^ len o • o.out) = _
  rw [returns]

theorem test {K : Type} [Field K] [Algebra R K] (ξ : K) (o : Orbit n X) :
    Admissible (lines u) ξ o ↔
      algebraMap R K (u.c (cycle n n ^ len o) o.out : R) = ξ ^ len o := by
  unfold Admissible
  rw [returned]

end RightAction

end LieVertices

end
end CommutingLifts
