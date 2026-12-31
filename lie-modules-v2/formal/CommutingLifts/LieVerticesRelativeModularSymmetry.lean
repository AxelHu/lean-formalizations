module
public import CommutingLifts.LieVerticesRelativeStabilizerAction
public import CommutingLifts.LieVerticesRelativeResidue
public import CommutingLifts.LieVerticesRelativeShortMotion

/-!
# Acting on modular invariant classes before taking the last face
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}


theorem Motion.inside_iff (m : Motion E Y) (a : List P) :
    Inside E (a.map m.perm) ↔ Inside E a := by
  have he (x : P) : m.perm x ≤ E ↔ x ≤ E := by
    simpa only [m.high] using m.perm.le_iff_le (x := x) (y := E)
  simp only [Inside,List.forall_mem_map,he]

open Module Submodule OrderDual Translations

namespace Primal.Origin.Change

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {m : Origin K V} {U : Submodule K V} (g : m.Change U)
    [Fintype (Space K V)] {R : Type} [CommRing R]

theorem translate_forget (h : U ≤ m.plane) (f : m.invariants R h) (a : List (Space K V)) :
    (m.split R h f.val).val (a.map (g.direction h).perm) =
      (m.split R h f.val).val (a.map g.high.perm) := by
  have hv := m.fixed_plane h f (-g.offset) (a.map g.high.perm)
  have he : (m.action le_rfl h).send (-g.offset) (a.map g.high.perm) = a.map (g.direction h).perm := by
    rw [Translations.send,List.map_map]
    exact List.map_congr_left fun x _ => (g.linear_move h x).symm
  rwa [he] at hv

theorem fixed_portion (h : U ≤ m.plane) (f : m.invariants R h) (a : List (Space K V)) :
    portion (toDual m.axis) (m.split R h (g.onFixed h R f).val).val a =
    g.low.pull R R (portion (toDual m.axis) (m.split R h f.val).val
      (a.map (g.direction h).perm)) := by
  unfold portion
  rw [(g.direction h).inside_iff,g.translate_forget]
  split
  · exact congrArg (fun z : top R (m.smaller R U) (⊤ : Space K V) (toDual U) => z.val a)
      (g.motion.join_natural g.middle (show toDual m.plane ≤ toDual U from h) le_top f.val)
  · rw [map_zero]

variable [Fintype U] [Fintype K]

theorem modular_at (hp : (Fintype.card K : R) = 0) (h : U ≤ m.plane)
    (f : m.invariants R h) (a : List (Space K V)) :
    (m.modularQuotient R hp h (Submodule.Quotient.mk (g.onFixed h R f))).val a =
    g.low.pull R R ((m.modularQuotient R hp h (Submodule.Quotient.mk f)).val
      (a.map (g.direction h).perm)) := by
  rw [m.modularQuotient_at,m.modularQuotient_at]
  unfold lastFace
  rw [map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (g.direction h).perm.toEquiv
    (fun z => g.low.pull R R (portion (toDual m.axis) (m.split R h f.val).val
      (a.map (g.direction h).perm ++ [z]))))
  exact sum_congr rfl fun z _ => by
    rw [g.fixed_portion,List.map_append]
    rfl

end Primal.Origin.Change

end
end CommutingLifts.LieVertices.Relative
