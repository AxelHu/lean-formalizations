module
public import CommutingLifts.LieVerticesRelativeShearNaturality
public import CommutingLifts.LieVerticesRelativeAffineObstruction

/-!
# Translation on the quotient of fixed chains by norm images
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Origin

variable (m : Origin K V) {U D X : Submodule K V} [FiniteDimensional K V]

variable [Fintype (Space K V)] {R : Type} [CommRing R]

theorem fixed_plane (h : U ≤ m.plane) (f : m.invariants R h) :
    (m.action le_rfl h).Constant (m.split R h f.val).val :=
  m.constant_plane h (mem_top.mp (m.split R h f.val).property).support
    ((m.split_fixed R h f.val).mp f.property)

theorem fixed_split_move (h : U ≤ m.plane) (v : m.plane)
    (f : m.invariants R h) (a : List (Space K V)) :
    (m.split R h ((m.translation v).pull R R f.val)).val a =
      ((m.translation v).lower (m.stable h v)).pull R R ((m.split R h f.val).val a) := by
  rw [split,Motion.join_natural _ (m.stable h v)]
  exact congrArg (((m.translation v).lower (m.stable h v)).pull R R)
    (m.fixed_plane h f v a)

variable [Fintype U] [Fintype K]

theorem modular_move (hp : (Fintype.card K : R) = 0) (h : U ≤ m.plane)
    (v : m.plane) (f g : m.invariants R h) (hg : g.val = (m.translation v).pull R R f.val)
    (a : List (Space K V)) :
    (m.modularQuotient R hp h (Submodule.Quotient.mk g)).val a =
      ((m.translation v).lower (m.stable h v)).pull R R
        ((m.modularQuotient R hp h (Submodule.Quotient.mk f)).val a) := by
  rw [m.modularQuotient_at,m.modularQuotient_at,hg]
  unfold Translations.lastFace
  rw [map_sum]
  apply sum_congr rfl
  intro x _
  unfold portion
  split
  · exact m.fixed_split_move h v f _
  · rw [map_zero]

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
