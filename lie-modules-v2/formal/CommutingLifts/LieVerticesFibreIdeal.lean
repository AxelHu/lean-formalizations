module
public import CommutingLifts.LieVerticesVerticalKernel

/-!
# Descent of the endomorphism ring of an induced principal ideal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Fibre
namespace Section

open MonoidAlgebra Module Submodule

variable {K G H : Type} [Field K] [Group G] [Group H] (s : Section G H)

local notation "A" => MonoidAlgebra K G
local notation "R" => MonoidAlgebra K H

local notation "I" => Submodule.span (MonoidAlgebra K H)
local notation "J" => Submodule.span (MonoidAlgebra K G)

variable (w : MonoidAlgebra K H)

def enter (x : ↥(I {w})) : ↥(J {s.up K w}) := by
  refine ⟨s.up K x.val,?_⟩
  obtain ⟨b,hb⟩ := mem_span_singleton.mp x.property
  change b * w = x.val at hb
  exact mem_span_singleton.mpr ⟨s.up K b,(map_mul _ _ _).symm.trans (congrArg (s.up K) hb)⟩

def exit (x : ↥(J {s.up K w})) : ↥(I {w}) := by
  refine ⟨s.down K x.val,?_⟩
  obtain ⟨a,ha⟩ := mem_span_singleton.mp x.property
  change a * s.up K w = x.val at ha
  apply mem_span_singleton.mpr
  exact ⟨s.down K a,by rw [← ha,map_mul,s.left];rfl⟩

theorem exit_enter (x : ↥(I {w})) : s.exit w (s.enter w x) = x :=
  Subtype.ext (s.left x.val)

theorem enter_smul (r : R) (x : ↥(I {w})) : s.enter w (r • x) = s.up K r • s.enter w x :=
  Subtype.ext (map_mul (s.up K) r x.val)

theorem exit_smul (a : A) (x : ↥(J {s.up K w})) :
    s.exit w (a • x) = s.down K a • s.exit w x :=
  Subtype.ext (map_mul (s.down K) a x.val)

def point : ↥(I {w}) := ⟨w,mem_span_singleton_self w⟩

def start : ↥(J {s.up K w}) := s.enter w (point w)

theorem generated (x : ↥(J {s.up K w})) : ∃ a : A, a • s.start w = x := by
  obtain ⟨a,ha⟩ := mem_span_singleton.mp x.property
  exact ⟨a,Subtype.ext ha⟩

def red (f : End A ↥(J {s.up K w})) : End R ↥(I {w}) where
  toFun x := s.exit w (f (s.enter w x))
  map_add' x y := by
    have he : s.enter w (x+y) = s.enter w x + s.enter w y :=
      Subtype.ext (map_add (s.up K) x.val y.val)
    rw [he,map_add]
    exact Subtype.ext (map_add (s.down K) _ _)
  map_smul' b x := by
    rw [s.enter_smul,map_smul,s.exit_smul,s.left]
    rfl

theorem exit_end (f : End A ↥(J {s.up K w})) (x : ↥(J {s.up K w})) :
    s.exit w (f x) = s.red w f (s.exit w x) := by
  obtain ⟨a,rfl⟩ := s.generated w x
  rw [map_smul,s.exit_smul,s.exit_smul,map_smul,start,s.exit_enter]
  rfl

def reduce : End A ↥(J {s.up K w}) →+* End R ↥(I {w}) where
  toFun := s.red w
  map_zero' := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (map_zero (s.down K))
  map_one' := LinearMap.ext fun x => s.exit_enter w x
  map_add' f g := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (map_add (s.down K) (f (s.enter w x)).val (g (s.enter w x)).val)
  map_mul' f g := LinearMap.ext fun x => s.exit_end w f (g (s.enter w x))

theorem reduce_apply (f : End A ↥(J {s.up K w})) (x : ↥(I {w})) :
    (s.reduce w f) x = s.exit w (f (s.enter w x)) := rfl

end Section
end Fibre

end LieVertices

end
end CommutingLifts
