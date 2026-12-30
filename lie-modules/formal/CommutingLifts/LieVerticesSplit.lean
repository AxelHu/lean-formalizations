module
public import CommutingLifts.LieVerticesDifferential

/-!
# A split differential gives an algebra comparison on homotopy endomorphisms
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Differential

variable {R A : Type} [Ring R] [Ring A] {d : R}

/-- Additive splitting of the endomorphism complex about its homology.
Only the homology map on cycles respects products. -/
structure Split (d : R) (A : Type) [Ring A] where
  sq : d*d = 0
  proj : R →+ A
  sectionMap : A →+ R
  up : R →+ R
  down : R →+ R
  retract : ∀ a, proj (sectionMap a) = a
  closed : ∀ a, d * sectionMap a = sectionMap a * d
  exacts : ∀ h, proj (d*h + h*d) = 0
  homotopy : ∀ x, sectionMap (proj x) + (d*up x + up x*d) + down (d*x - x*d) = x
  unit : proj 1 = 1
  mult : ∀ x y, d*x = x*d → d*y = y*d → proj (x*y) = proj x * proj y

namespace Split

variable (c : Split d A)

def onCyclesAlg : cycles d →+* A where
  toFun x := c.proj x.val
  map_one' := c.unit
  map_zero' := map_zero c.proj
  map_add' x y := map_add c.proj x.val y.val
  map_mul' x y := c.mult _ _ (cycle x) (cycle y)

theorem kernel : nulls d = c.onCyclesAlg.ker := by
  ext x
  constructor
  · rintro ⟨h, hh⟩
    change c.proj x.val = 0
    rw [← hh, c.exacts]
  · intro hx
    change c.proj x.val = 0 at hx
    refine ⟨c.up x.val, ?_⟩
    have h := c.homotopy x.val
    rwa [hx, map_zero, zero_add, cycle x, sub_self, map_zero, add_zero] at h

theorem onto : Function.Surjective c.onCyclesAlg :=
  fun a => ⟨⟨_, c.closed a⟩, c.retract a⟩

def comparison : Homotopy d ≃+* A :=
  (Ideal.quotEquivOfEq c.kernel).trans (RingHom.quotientKerEquivOfSurjective c.onto)

@[simp] theorem comparison_mk (x : cycles d) :
    c.comparison (Ideal.Quotient.mk _ x) = c.proj x.val := rfl

theorem corrected (x : R) :
    d * (x - c.down (d*x - x*d)) = (x - c.down (d*x - x*d)) * d := by
  rw [← eq_sub_iff_add_eq.mpr (c.homotopy x), mul_add, add_mul, c.closed,
    mul_add, add_mul, ← mul_assoc d d, mul_assoc _ d d, c.sq, zero_mul, mul_zero,
    zero_add, add_zero, mul_assoc]

variable {G : Type} [Group G] [MulSemiringAction G R] [MulSemiringAction G A]

/-- The section and homotopies need equivariance only on the chosen subgroup. -/
structure Equivariant (P : Subgroup G) : Prop where
  fixed : ∀ g : G, g • d = d
  proj : ∀ (g : P) x, c.proj (g • x) = g • c.proj x
  sectionMap : ∀ (g : P) a, c.sectionMap (g • a) = g • c.sectionMap a
  up : ∀ (g : P) x, c.up (g • x) = g • c.up x
  down : ∀ (g : P) x, c.down (g • x) = g • c.down x
  natural : ∀ (g : NormGroup P) x, d*x = x*d → c.proj (g.val • x) = g.val • c.proj x

end Split
end Differential

end LieVertices

end
end CommutingLifts
