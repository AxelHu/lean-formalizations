module
public import CommutingLifts.LieVerticesRelativeDual
public import CommutingLifts.LieVerticesRelativeModular

/-!
# Actual affine translations in homogeneous coordinates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Homogeneous coordinate t and the chosen point on the level t = 1. -/
structure Origin (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  t : V →ₗ[K] K
  o : V
  unit : t o = 1

def standard (K V : Type) [Field K] [AddCommGroup V] [Module K V] : Origin K (K × V) :=
  ⟨LinearMap.fst K K V,(1,0),rfl⟩

namespace Origin

variable (m : Origin K V) {U D X : Submodule K V}

abbrev plane := LinearMap.ker m.t

abbrev axis := K ∙ m.o

theorem ne_zero : m.o ≠ 0 := by
  intro he
  have h := m.unit
  rw [he,map_zero] at h
  exact zero_ne_one h

theorem axis_rank : finrank K m.axis = 1 := finrank_span_singleton m.ne_zero

theorem mem_plane {x : V} : x ∈ m.plane ↔ m.t x = 0 := LinearMap.mem_ker

theorem axis_not_le (hu : U ≤ m.plane) : ¬m.axis ≤ U := by
  intro he
  have hz := m.mem_plane.mp (hu ((span_singleton_le_iff_mem _ _).mp he))
  exact one_ne_zero (m.unit.symm.trans hz)

def shift (u : V) (hu : m.t u = 0) : V ≃ₗ[K] V where
  toFun x := x + m.t x • u
  invFun x := x - m.t x • u
  left_inv x := by simp [hu]
  right_inv x := by simp [hu]
  map_add' x y := by simp only [map_add,add_smul]; abel
  map_smul' r x := by simp [smul_add,mul_smul]

def tau (h : U ≤ m.plane) (u : U) : V ≃ₗ[K] V :=
  m.shift u.val (m.mem_plane.mp (h u.property))

theorem tau_apply (h : U ≤ m.plane) (u : U) (x : V) :
    m.tau h u x = x + m.t x • u.val := rfl

theorem tau_back (h : U ≤ m.plane) (u : U) (x : V) :
    (m.tau h u).symm x = x - m.t x • u.val := rfl

theorem uniform (h : U ≤ m.plane) (u : U) (hx : u.val ∈ X) :
    X.map (m.tau h u).toLinearMap = X := by
  ext v
  rw [Submodule.mem_map_equiv,m.tau_back]
  exact X.sub_mem_iff_left (X.smul_mem _ hx)

theorem fixes_plane (h : U ≤ m.plane) (u : U) (hx : X ≤ m.plane) :
    X.map (m.tau h u).toLinearMap = X := by
  ext v
  constructor
  · rintro ⟨x,hx',rfl⟩
    change m.tau h u x ∈ X
    rwa [m.tau_apply,m.mem_plane.mp (hx hx'),zero_smul,add_zero]
  · intro hv
    exact ⟨v,hv,show m.tau h u v = v by rw [m.tau_apply,m.mem_plane.mp (hx hv),
      zero_smul,add_zero]⟩

variable [FiniteDimensional K V]

theorem cut : Cut (⊤ : Space K V) (toDual m.axis) := cut_of_line m.axis_rank

omit [FiniteDimensional K V] in
theorem side (h : U ≤ m.plane) : Side ⊤ (toDual m.axis) (toDual U) :=
  ⟨le_top,m.axis_not_le h⟩

def action (h : U ≤ m.plane) (hd : D ≤ m.plane) :
    Translations U (⊤ : Space K V) (toDual D) where
  move u := {
    perm := (Submodule.orderIsoMapComap (m.tau h u)).dual
    preserve := dim_map _
    high := map_top _
    base := congrArg toDual (m.fixes_plane h u hd) }
  zero X := by
    change toDual ((ofDual X).map (m.tau h 0).toLinearMap) = X
    rw [m.uniform h 0 ((ofDual X).zero_mem)]
    rfl
  add u v X := by
    change toDual ((ofDual X).map (m.tau h (u+v)).toLinearMap) =
      toDual (((ofDual X).map (m.tau h u).toLinearMap).map (m.tau h v).toLinearMap)
    rw [← Submodule.map_comp]
    have he : (m.tau h (u+v)).toLinearMap =
        (m.tau h v).toLinearMap.comp (m.tau h u).toLinearMap := by
      ext x
      change m.tau h (u+v) x = m.tau h v (m.tau h u x)
      simp [m.tau_apply,m.mem_plane.mp (h u.property),add_assoc,smul_add]
    rw [he]

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
