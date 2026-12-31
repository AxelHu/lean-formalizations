module
public import CommutingLifts.LieVerticesRelativeOrigin
public import Mathlib.FieldTheory.Finiteness

/-!
# The actual chamber and panel fibres of the translation action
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

theorem axis_iff (h : U ≤ m.plane) (u : U) (x : Space K V) :
    ((m.action h h).move u).perm x ≤ toDual m.axis ↔ m.o - u.val ∈ ofDual x := by
  change m.axis ≤ (ofDual x).map (m.tau h u).toLinearMap ↔ _
  rw [axis,span_singleton_le_iff_mem,Submodule.mem_map_equiv,m.tau_back,m.unit,one_smul]

theorem stabilizing_iff [Fintype U] (h : U ≤ m.plane) (u : U) {x : Space K V}
    (hx : x ≤ toDual m.axis) :
    u ∈ (m.action h h).stabilizing (toDual m.axis) x ↔ u.val ∈ ofDual x := by
  have ho : m.o ∈ ofDual x := (span_singleton_le_iff_mem _ _).mp hx
  rw [Translations.stabilizing,mem_filter,and_iff_right (mem_univ _),m.axis_iff]
  exact (ofDual x).sub_mem_iff_right ho

theorem defect {x : Space K V} (hc : x ⊓ toDual U = ⊥) :
    dim (toDual U) + dim x + finrank K (ofDual x ⊓ U : Submodule K V) =
      dim (⊤ : Space K V) := by
  have hm := Geometry.modular x (toDual U)
  have hd := dim_add (ofDual x ⊓ U)
  change finrank K (ofDual x ⊓ U : Submodule K V) + dim (x ⊔ toDual U) = finrank K V at hd
  rw [hc,Geometry.zero] at hm
  rw [dim_top]
  omega

theorem one_section (h : U ≤ m.plane) (x : Space K V)
    (hc : x ⊓ toDual U = ⊥) (hr : dim (toDual U) + dim x = dim (⊤ : Space K V)) :
    ∃! u : U, ((m.action h h).move u).perm x ≤ toDual m.axis := by
  have he : ofDual x ⊔ U = ⊤ := hc
  have ho : m.o ∈ ofDual x ⊔ U := by rw [he]; exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp ho
  have hz : ofDual x ⊓ U = ⊥ := Submodule.finrank_eq_zero.mp (by have := defect hc; omega)
  have hm : m.o - b ∈ ofDual x := by rwa [← hab,add_sub_cancel_right]
  refine ⟨⟨b,hb⟩,(m.axis_iff h _ x).mpr hm,?_⟩
  intro u hu
  have hx := (ofDual x).sub_mem hm ((m.axis_iff h _ x).mp hu)
  rw [sub_sub_sub_cancel_left] at hx
  have ht : u.val - b ∈ ofDual x ⊓ U := ⟨hx,U.sub_mem u.property hb⟩
  rw [hz,Submodule.mem_bot,sub_eq_zero] at ht
  exact Subtype.ext ht

theorem prior_order [Fintype U] [Fintype K] (h : U ≤ m.plane) {x : Space K V}
    (hx : x ≤ toDual m.axis) (hc : x ⊓ toDual U = ⊥)
    (hr : dim (toDual U) + dim x + 1 = dim (⊤ : Space K V)) :
    ((m.action h h).stabilizing (toDual m.axis) x).card = Fintype.card K := by
  have he : finrank K (ofDual x ⊓ U : Submodule K V) = finrank K K := by
    rw [Module.finrank_self]
    have := defect hc
    omega
  let e : {u : U // u ∈ (m.action h h).stabilizing (toDual m.axis) x} ≃ ↥(ofDual x ⊓ U) :=
    { toFun := fun u => ⟨u.val.val,(m.stabilizing_iff h u.val hx).mp u.property,u.val.property⟩
      invFun := fun v => ⟨⟨v.val,v.property.2⟩,(m.stabilizing_iff h _ hx).mpr v.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (e.trans (LinearEquiv.ofFinrankEq _ _ he).toEquiv)

theorem fibres [Fintype U] [Fintype K] (h : U ≤ m.plane) :
    (m.action h h).Fibres (toDual m.axis) (Fintype.card K) := by
  constructor
  · exact fun x _ => m.one_section h x
  · exact fun _ hx hc hr => m.prior_order h hx hc hr
  · intro x hx u hu y hy
    have hm := (m.stabilizing_iff h u hx).mp hu
    exact congrArg toDual (m.uniform h u (X := ofDual y) ((show ofDual x ≤ ofDual y from hy) hm))

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
