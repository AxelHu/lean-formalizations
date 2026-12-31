module
public import CommutingLifts.LieVerticesFlatDegree
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# An affine hyperplane in a flat relative to its chosen base point
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module AffineSubspace
namespace Flags.Flat
variable {R V : Type} [Field R] [AddCommGroup V] [Module R V]

namespace Hyperplane
variable {A : AffineSubspace R V} {x : V} (hx : x ∈ A)

abbrev Form (A : AffineSubspace R V) := Module.Dual R A.direction

def locus (x : V) (f : Form A) : AffineSubspace R V :=
  (({1} : AffineSubspace R R).comap f.toAffineMap).map
    ((AffineEquiv.constVAdd R V x).toAffineMap.comp A.direction.subtype.toAffineMap)

theorem mem {f : Form A} {y : V} :
    y ∈ locus x f ↔ ∃ v : A.direction, f v = 1 ∧ x + v.val = y := by
  rw [locus,AffineSubspace.mem_map]
  apply exists_congr
  intro v
  change (f v ∈ ({1} : AffineSubspace R R) ∧ x+v.val = y) ↔ _
  rw [AffineSubspace.mem_singleton_iff]

theorem test (x : V) (f : Form A) (v : A.direction) :
    x + v.val ∈ locus x f ↔ f v = 1 := by
  rw [mem]
  constructor
  · rintro ⟨w,h,e⟩
    rwa [← (show w = v from Subtype.ext (add_left_cancel e))]
  · exact fun h => ⟨_,h,rfl⟩

include hx in
theorem inside (f : Form A) : locus x f ≤ A := by
  intro y hy
  obtain ⟨v,_,rfl⟩ := mem.mp hy
  rw [add_comm]
  exact vadd_mem_of_mem_direction v.property hx

theorem avoids (x : V) (f : Form A) : x ∉ locus x f := by
  simpa only [Submodule.coe_zero,add_zero,map_zero,zero_ne_one,iff_false] using test x f 0

theorem achieves {f : Form A} (ne : f ≠ 0) : ∃ v, f v = 1 := by
  obtain ⟨u,hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! h
    exact ne (LinearMap.ext h)
  exact ⟨(f u)⁻¹ • u,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hu]⟩

theorem generated {f : Form A} (ne : f ≠ 0) {W : Submodule R A.direction}
    (h : ∀ v, f v = 1 → v ∈ W) : W = ⊤ := by
  obtain ⟨u,hu⟩ := achieves ne
  apply top_unique
  intro v _
  have hz : f (v + (1-f v) • u) = 1 := by
    rw [map_add,map_smul,hu,smul_eq_mul,mul_one]
    abel
  simpa using W.sub_mem (h _ hz) (W.smul_mem (1-f v) (h _ hu))

include hx in
theorem fills {f : Form A} (ne : f ≠ 0) : locus x f ⊔ {x} = A := by
  apply le_antisymm (sup_le (inside hx f) fun y hy => by rwa [eq_of_mem_singleton hy])
  let W := locus x f ⊔ {x}
  have hw : x ∈ W := (le_sup_right : ({x} : AffineSubspace R V) ≤ W)
    (AffineSubspace.mem_singleton _)
  have ht : W.direction.comap A.direction.subtype = ⊤ := by
    apply generated ne
    intro v hv
    apply (vadd_mem_iff_mem_direction v.val hw).mp
    change v.val + x ∈ W
    rw [add_comm]
    exact (le_sup_left : locus x f ≤ W) ((test x f v).mpr hv)
  intro y hy
  have he : (⟨y-x,vsub_mem_direction hy hx⟩ : A.direction) ∈
      W.direction.comap A.direction.subtype := by rw [ht]; exact Submodule.mem_top
  exact (vsub_right_mem_direction_iff_mem hw y).mp he

def make (hx : x ∈ A) (f : {f : Form A // f ≠ 0}) : Complement ⊥ {x} A :=
  ⟨locus x f.val,fills hx f.property,by
    apply bot_unique
    intro y hy
    change y ∈ locus x f.val ∧ y ∈ ({x} : AffineSubspace R V) at hy
    have : y = x := eq_of_mem_singleton hy.2
    exact (avoids x f.val (this ▸ hy.1)).elim⟩

end Hyperplane
end Flags.Flat

end LieVertices

end
end CommutingLifts
