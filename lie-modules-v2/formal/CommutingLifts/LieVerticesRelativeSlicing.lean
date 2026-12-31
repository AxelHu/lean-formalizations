module
public import CommutingLifts.LieVerticesRelativeModel
public import CommutingLifts.LieVerticesRelativeFlagView

/-!
# The genuine affine flat in the chart of first coordinate one
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module OrderDual Geometry Primal

namespace Affine

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def flat (X : Space K (K × V)) : AffineSubspace K V where
  carrier := {v | ((1 : K),v) ∈ ofDual X}
  smul_vsub_vadd_mem' := by
    intro r x y z hx hy hz
    have h := (ofDual X).add_mem ((ofDual X).smul_mem r
      ((ofDual X).sub_mem (show ((1 : K),x) ∈ ofDual X from hx) hy)) hz
    change ((1 : K),r • (x-y) + z) ∈ ofDual X
    change (r • ((1 : K)-1) + 1,r • (x-y) + z) ∈ ofDual X at h
    simpa using h

theorem mem_flat {X : Space K (K × V)} {x : V} :
    x ∈ flat X ↔ ((1 : K),x) ∈ ofDual X := Iff.rfl

theorem point (X : Space K (K × V)) (h : X ⊓ toDual (standard K V).plane = ⊥) :
    ∃ x, x ∈ flat X := by
  obtain ⟨w,hw⟩ := (standard K V).point_of_spanning (X := ofDual X) h
  have he : (standard K V).o + w.val = (1,w.val.2) :=
    Prod.ext (show (1 : K) + w.val.1 = 1 by rw [show w.val.1 = 0 from w.property,add_zero])
      (show (0 : V) + w.val.2 = _ from zero_add _)
  exact ⟨w.val.2,mem_flat.mpr (he ▸ hw)⟩

theorem detect {X Y : Space K (K × V)} (h : X ⊓ toDual (standard K V).plane = ⊥) :
    flat X ≤ flat Y ↔ Y ≤ X := by
  obtain ⟨p,hp⟩ := point X h
  constructor
  · intro hs
    change ofDual X ≤ ofDual Y
    rintro ⟨t,v⟩ hv
    have hs' := (ofDual X).add_mem hv ((ofDual X).smul_mem (1-t) (mem_flat.mp hp))
    change (t+(1-t)*1,v + (1-t) • p) ∈ ofDual X at hs'
    rw [mul_one, add_sub_cancel] at hs'
    have hv' := mem_flat.mp (hs (mem_flat.mpr hs'))
    have hm := (ofDual Y).sub_mem hv' ((ofDual Y).smul_mem (1-t) (mem_flat.mp (hs hp)))
    change (1 - (1-t)*1,v + (1-t) • p - (1-t) • p) ∈ ofDual Y at hm
    rwa [mul_one,sub_sub_cancel,add_sub_cancel_right] at hm
  · intro hs _ hv
    exact mem_flat.mpr ((show ofDual X ≤ ofDual Y from hs) (mem_flat.mp hv))

theorem flat_bot : flat (⊥ : Space K (K × V)) = ⊤ := by
  exact top_unique fun x _ => mem_flat.mpr (show ((1 : K),x) ∈ (⊤ : Submodule K (K × V)) from
    trivial)

end Affine

end
end CommutingLifts.LieVertices.Relative
