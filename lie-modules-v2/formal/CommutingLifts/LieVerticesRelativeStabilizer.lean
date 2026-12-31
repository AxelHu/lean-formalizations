module
public import CommutingLifts.LieVerticesRelativeLarger

/-!
# The full affine stabilizer and its two linear actions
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

/-- An affine symmetry in homogeneous coordinates preserving the direction U. -/
structure Change (m : Origin K V) (U : Submodule K V) where
  e : V ≃ₗ[K] V
  time (x : V) : m.t (e x) = m.t x
  sub : U.map e.toLinearMap = U

namespace Change

variable {m : Origin K V} {U : Submodule K V} (g : m.Change U)

theorem plane : m.plane.map g.e.toLinearMap = m.plane := by
  ext x
  rw [Submodule.mem_map_equiv,m.mem_plane,m.mem_plane,← g.time (g.e.symm x),g.e.apply_symm_apply]

def restricted : Equiv.Perm U := g.e.toEquiv.subtypeEquiv (fun x => by
  change x ∈ U ↔ g.e x ∈ U
  have he : g.e x ∈ U.map g.e.toLinearMap ↔ x ∈ U := by
    rw [Submodule.mem_map_equiv,g.e.symm_apply_apply]
  rw [g.sub] at he
  exact he.symm)

def offset : m.plane :=
  ⟨g.e m.o - m.o,m.mem_plane.mpr (by rw [map_sub,g.time,sub_self])⟩

def linear (h : U ≤ m.plane) : m.Change U where
  e := g.e.trans (m.tau le_rfl (-g.offset))
  time x := by
    change m.t (m.tau le_rfl (-g.offset) (g.e x)) = _
    rw [m.tau_apply,map_add,map_smul,m.mem_plane.mp (-g.offset).property,smul_zero,add_zero,g.time]
  sub := by
    change U.map ((m.tau le_rfl (-g.offset)).toLinearMap.comp g.e.toLinearMap) = U
    rw [Submodule.map_comp,g.sub,m.fixes_plane le_rfl _ h]

theorem linear_origin (h : U ≤ m.plane) : (g.linear h).e m.o = m.o := by
  change m.tau le_rfl (-g.offset) (g.e m.o) = m.o
  rw [m.tau_apply,g.time,m.unit,one_smul]
  change g.e m.o + -(g.e m.o - m.o) = m.o
  abel

theorem axis (h : U ≤ m.plane) : m.axis.map (g.linear h).e.toLinearMap = m.axis := by
  rw [Origin.axis,Submodule.map_span,Set.image_singleton]
  change K ∙ (g.linear h).e m.o = _
  rw [g.linear_origin]

variable [FiniteDimensional K V]

def motion : Motion (⊤ : Space K V) (toDual m.plane) where
  perm := (Submodule.orderIsoMapComap g.e).dual
  preserve := dim_map _
  high := map_top _
  base := congrArg toDual g.plane

theorem middle : g.motion.perm (toDual U) = toDual U := congrArg toDual g.sub

def high : Motion (⊤ : Space K V) (toDual U) := g.motion.upper g.middle

def low : Motion (toDual U) (toDual m.plane) := g.motion.lower g.middle

def direction (h : U ≤ m.plane) :
    Motion (toDual m.axis) (toDual U ⊓ toDual m.axis) where
  perm := (g.linear h).motion.perm
  preserve := (g.linear h).motion.preserve
  high := congrArg toDual (g.axis h)
  base := by
    rw [InfHomClass.map_inf,(g.linear h).middle]
    exact congrArg (toDual U ⊓ ·) (congrArg toDual (g.axis h))

theorem linear_move (h : U ≤ m.plane) (x : Space K V) :
    (g.direction h).perm x = ((m.action le_rfl h).move (-g.offset)).perm (g.high.perm x) := by
  change toDual ((ofDual x).map
    ((m.tau le_rfl (-g.offset)).toLinearMap.comp g.e.toLinearMap)) = _
  rw [Submodule.map_comp]
  rfl

end Change
end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
