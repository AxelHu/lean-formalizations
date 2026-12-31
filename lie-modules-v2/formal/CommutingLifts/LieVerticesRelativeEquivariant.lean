module
public import CommutingLifts.LieVerticesRelativeStabilizer

/-!
# Naturality of the direction formula for the whole affine stabilizer
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Origin.Change

variable {m : Origin K V} {U : Submodule K V} (g : m.Change U)
    [FiniteDimensional K V]

theorem conjugacy (h : U ≤ m.plane) (u : U) (x : Space K V) :
    ((m.action h le_rfl).move (g.restricted u)).perm (g.motion.perm x) =
      g.motion.perm (((m.action h le_rfl).move u).perm x) := by
  change toDual (((ofDual x).map g.e.toLinearMap).map (m.tau h (g.restricted u)).toLinearMap) =
    toDual (((ofDual x).map (m.tau h u).toLinearMap).map g.e.toLinearMap)
  have he : (m.tau h (g.restricted u)).toLinearMap.comp g.e.toLinearMap =
      g.e.toLinearMap.comp (m.tau h u).toLinearMap := by
    ext z
    change g.e z + m.t (g.e z) • g.e u.val = g.e (z + m.t z • u.val)
    rw [map_add,map_smul,g.time]
  rw [← Submodule.map_comp,← Submodule.map_comp,he]

variable [Fintype (Space K V)] [Fintype U] {R : Type} [CommRing R]

theorem norm_move (h : U ≤ m.plane) (f : m.affine R) :
    g.motion.pull R R ((m.action h le_rfl).norm R R f) =
      (m.action h le_rfl).norm R R (g.motion.pull R R f) := by
  apply Subtype.ext
  funext a
  change ((m.action h le_rfl).norm R R f).val (a.map g.motion.perm) = _
  rw [Translations.norm_apply,Translations.norm_apply,
    ← Equiv.sum_comp g.restricted (fun u => f.val ((m.action h le_rfl).send u (a.map g.motion.perm)))]
  apply sum_congr rfl
  intro u _
  change f.val ((m.action h le_rfl).send (g.restricted u) (a.map g.motion.perm)) =
    f.val (((m.action h le_rfl).send u a).map g.motion.perm)
  simp only [Translations.send,List.map_map,Function.comp_def,g.conjugacy]

def onImage (h : U ≤ m.plane) (R : Type) [CommRing R] : m.image R h →ₗ[R] m.image R h :=
  ((g.motion.pull R R).toLinearMap.comp (m.image R h).subtype).codRestrict _ (by
    intro f
    obtain ⟨v,hv⟩ := f.property
    change g.motion.pull R R f.val ∈ m.image R h
    rw [← hv]
    exact ⟨_,(g.norm_move h v).symm⟩)

theorem forget_offset (h : U ≤ m.plane) (f : m.image R h) (a : List (Space K V)) :
    (m.split R h f.val).val (a.map (g.direction h).perm) =
      (m.split R h f.val).val (a.map g.high.perm) := by
  have hv := m.split_constant R h f (-g.offset) (a.map g.high.perm)
  have he : (m.action le_rfl h).send (-g.offset) (a.map g.high.perm) = a.map (g.direction h).perm := by
    rw [Translations.send,List.map_map]
    exact List.map_congr_left fun x _ => (g.linear_move h x).symm
  rwa [he] at hv

variable [Fintype K]

theorem direction_natural (h : U ≤ m.plane) (f : m.image R h) :
    m.directionsRead R h (g.onImage h R f) =
      coeffEquiv _ _ (g.low.pull R R)
        ((g.direction h).pull R (m.smaller R U) (m.directionsRead R h f)) := by
  apply top_ext
  intro a ha
  rw [m.directionsRead_formula h _ _ ha.inside]
  change (m.split R h (g.motion.pull R R f.val)).val a =
    g.low.pull R R ((m.directionsRead R h f).val (a.map (g.direction h).perm))
  have hi := (((g.direction h).chamber a).mpr ha).inside
  rw [m.directionsRead_formula h f _ hi,g.forget_offset]
  exact congrArg (fun z : top R (m.smaller R U) (⊤ : Space K V) (toDual U) => z.val a)
    (g.motion.join_natural g.middle (show toDual m.plane ≤ toDual U from h) le_top f.val)

theorem invariant_natural (h : U ≤ m.plane) (f : m.image R h) :
    m.invariantTensor R h (g.onImage h R f) =
      TensorProduct.congr (g.low.pull R R) ((g.direction h).pull R R)
        (m.invariantTensor R h f) := by
  apply (tensor R (m.smaller R U) (show (toDual U ⊓ toDual m.axis) ≤ _ from inf_le_right)).injective
  rw [tensor_transport]
  simp only [invariantTensor,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact g.direction_natural h f

end Origin.Change
end Primal

end
end CommutingLifts.LieVertices.Relative
