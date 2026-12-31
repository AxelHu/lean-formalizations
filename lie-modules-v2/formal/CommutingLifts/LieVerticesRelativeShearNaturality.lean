module
public import CommutingLifts.LieVerticesRelativeEquivariant
public import CommutingLifts.LieVerticesRelativeDirectionNorm

/-!
# Translation is invisible on the relative direction factor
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


open scoped TensorProduct

def translateChange (h : U ≤ m.plane) (v : m.plane) : m.Change U where
  e := m.tau le_rfl v
  time x := by
    rw [m.tau_apply,map_add,map_smul,m.mem_plane.mp v.property,smul_zero,add_zero]
  sub := m.fixes_plane le_rfl v h

omit [FiniteDimensional K V] in
theorem translate_offset (h : U ≤ m.plane) (v : m.plane) :
    (m.translateChange h v).offset = v := by
  apply Subtype.ext
  change m.tau le_rfl v m.o - m.o = v.val
  rw [m.tau_apply,m.unit,one_smul,add_sub_cancel_left]

omit [FiniteDimensional K V] in
theorem translate_identity (h : U ≤ m.plane) (v : m.plane) :
    ((m.translateChange h v).linear h).e = LinearEquiv.refl K V := by
  ext x
  change m.tau le_rfl (-(m.translateChange h v).offset) (m.tau le_rfl v x) = x
  rw [m.translate_offset,m.tau_apply,m.tau_apply,map_add,map_smul,
    m.mem_plane.mp v.property,smul_zero,add_zero]
  change x + m.t x • v.val + m.t x • (-v.val) = x
  rw [smul_neg,add_neg_cancel_right]

theorem translate_perm (h : U ≤ m.plane) (v : m.plane) (x : Space K V) :
    ((m.translateChange h v).direction h).perm x = x := by
  change toDual ((ofDual x).map ((m.translateChange h v).linear h).e.toLinearMap) = _
  rw [m.translate_identity]
  change toDual ((ofDual x).map LinearMap.id) = _
  rw [Submodule.map_id]
  rfl

variable [Fintype (Space K V)] [Fintype U] [Fintype K]

omit [Fintype U] [Fintype K] in
theorem translate_factor (R : Type) [CommRing R] (h : U ≤ m.plane) (v : m.plane) :
    ((m.translateChange h v).direction h).pull R R =
      LinearEquiv.refl R (m.directions R U) := by
  apply LinearEquiv.ext
  intro f
  apply Subtype.ext
  funext a
  exact congrArg f.val (map_fixed fun x _ => m.translate_perm h v x)

theorem translate_tensor (R : Type) [CommRing R] (h : U ≤ m.plane) (v : m.plane)
    (f : m.image R h) :
    m.invariantTensor R h ((m.translateChange h v).onImage h R f) =
      TensorProduct.congr (((m.translation v).lower (m.stable h v)).pull R R)
        (LinearEquiv.refl R (m.directions R U)) (m.invariantTensor R h f) := by
  rw [(m.translateChange h v).invariant_natural,m.translate_factor]
  rfl

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
