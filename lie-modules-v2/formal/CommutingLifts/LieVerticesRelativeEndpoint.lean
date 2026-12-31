module
public import CommutingLifts.LieVerticesRelativeAffineObstruction
public import CommutingLifts.LieVerticesRelativeMultiplicity

/-!
# Full translations, including the ordinary linear building in modular characteristic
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


omit [FiniteDimensional K V] in
theorem plane_axis : m.plane ⊔ m.axis = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact Submodule.mem_sup.mpr ⟨(m.center x).val,(m.center x).property,m.t x • m.o,
    m.axis.smul_mem _ (Submodule.mem_span_singleton_self _),sub_add_cancel _ _⟩

omit [FiniteDimensional K V] in
theorem plane_dual : toDual m.plane ⊓ toDual m.axis = ⊥ := congrArg toDual m.plane_axis

theorem dim_axis : dim (toDual m.axis) = finrank K m.plane := by
  have he := m.t.finrank_range_add_finrank_ker
  have ht : LinearMap.range m.t = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    exact ⟨x • m.o,by rw [map_smul,m.unit,smul_eq_mul,mul_one]⟩
  rw [ht,finrank_top,finrank_self] at he
  have := dim_add m.axis
  rw [m.axis_rank] at this
  change dim (toDual m.axis) = finrank K (LinearMap.ker m.t)
  omega

variable [Fintype (Space K V)] [Fintype m.plane] [Fintype K]

theorem full_image (R : Type) [CommRing R] (ha : 0 < finrank K m.plane) :
    m.image R (U := m.plane) le_rfl = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  change f = 0
  let w : m.image R (U := m.plane) le_rfl := ⟨f,hf⟩
  suffices w = 0 from congrArg Subtype.val this
  apply (m.directionsRead R (U := m.plane) le_rfl).injective
  rw [map_zero]
  have hz (g : top R (m.smaller R m.plane) (toDual m.axis)
      (toDual m.plane ⊓ toDual m.axis)) : g = 0 := by
    revert g
    rw [m.plane_dual]
    exact cone_vanish (m.dim_axis.symm ▸ ha)
  exact hz _

theorem full_integral (ha : 0 < finrank K m.plane) :
    m.invariants ℤ (U := m.plane) le_rfl = ⊥ := by
  rw [← m.integral,m.full_image ℤ ha]

/-- Descending flags of proper nonzero subspaces of the plane, encoded
as subspaces through the axis and with both endpoints deleted. -/
abbrev linearBuilding (R : Type) [CommRing R] := truncated R R (toDual m.axis) ⊥

def fullModular (R : Type) [CommRing R] (hp : (Fintype.card K : R) = 0)
    (ha : 0 < finrank K m.plane) :
    m.invariants R (U := m.plane) le_rfl ≃ₗ[R] m.linearBuilding R := by
  have e : Translations.partialTop R (m.smaller R m.plane) (toDual m.axis)
      (toDual m.plane ⊓ toDual m.axis) ≃ₗ[R] m.linearBuilding R := by
    rw [m.plane_dual]
    have hd : 0 < dim (toDual m.axis) := m.dim_axis.symm ▸ ha
    exact (coneBoundary R (m.smaller R m.plane) hd).trans
      (reduceShort R (m.smaller R m.plane) (toDual m.axis) ⊥ (emptyEquiv R R (toDual m.plane)).symm)
  exact (m.fixedDirections R hp (U := m.plane) le_rfl).trans e

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
