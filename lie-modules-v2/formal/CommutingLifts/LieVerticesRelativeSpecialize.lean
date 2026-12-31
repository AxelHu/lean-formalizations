module
public import CommutingLifts.LieVerticesRelativeInvariants

/-!
# Canonical base change on the actual norm image
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open scoped TensorProduct
open Module Submodule OrderDual Geometry

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Origin

variable (m : Origin K V) {U D X : Submodule K V} [FiniteDimensional K V]

variable [Fintype (Space K V)] [Fintype U] [Fintype K]

variable {R : Type} [CommRing R]

omit [Fintype U] [Fintype K] in
def reduceAffine (r : R) (v : m.affine ℤ) : m.affine R :=
  let t : ℤ →ₗ[ℤ] R := (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight r
  let w := coeffMap (⊤ : Space K V) (toDual m.plane) t v
  ⟨w.val,mem_top.mp w.property⟩

omit [Fintype U] [Fintype K] in
theorem reduce_coeff (r : R) (v : m.affine ℤ) (a : List (Space K V)) :
    (m.reduceAffine r v).val a = v.val a • r := rfl

omit [Fintype K] in
theorem reduce_image (h : U ≤ m.plane) (r : R) (v : m.image ℤ h) :
    m.reduceAffine r v.val ∈ m.image R h := by
  obtain ⟨f,hf⟩ := v.property
  refine ⟨m.reduceAffine r f,?_⟩
  apply Subtype.ext
  funext a
  rw [m.reduce_coeff,← hf,Translations.norm_apply,Translations.norm_apply,sum_smul]
  exact sum_congr rfl (fun _ _ => rfl)

variable (d : Frame (toDual m.axis) (toDual U ⊓ toDual m.axis))
    (e : Frame (toDual U) (toDual m.plane))

def imageCoords (h : U ≤ m.plane) (R : Type) [CommRing R] :
    m.image R h ≃ₗ[R] (d.Index × e.Index → R) :=
  (m.directionsRead R h).trans
    ((d.coords R (m.smaller R U)).trans
      ((LinearEquiv.piCongrRight (fun _ : d.Index => e.coords R R)).trans
        (LinearEquiv.curry R R d.Index e.Index).symm))

theorem image_entry (h : U ≤ m.plane) (v : m.image R h) (i : d.Index × e.Index) :
    m.imageCoords d e h R v i =
      v.val.val (d.flag i.1 ++ raiseBy (finish ⊥ (d.flag i.1)) (e.flag i.2)) :=
  m.direction_coeff h v (d.actual i.1) (e.actual i.2)

include d e in
def changeCoords (h : U ≤ m.plane) (R : Type) [CommRing R] :
    R ⊗[ℤ] (m.image ℤ h) ≃ₗ[R] m.image R h :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
    (m.imageCoords d e h ℤ)).trans
    ((TensorProduct.piScalarRight ℤ R R (d.Index × e.Index)).trans (m.imageCoords d e h R).symm)

include d e in
theorem changeCoords_pure (h : U ≤ m.plane) (v : m.image ℤ h) (r : R) :
    m.changeCoords d e h R (r ⊗ₜ[ℤ] v) =
      (⟨m.reduceAffine r v.val,m.reduce_image h r v⟩ : m.image R h) := by
  apply (m.imageCoords d e h R).injective
  rw [changeCoords,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul,LinearEquiv.apply_symm_apply,
    TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul]
  funext i
  rw [m.image_entry,m.image_entry]
  rfl

def baseChange (h : U ≤ m.plane) (R : Type) [CommRing R] :
    R ⊗[ℤ] (m.image ℤ h) ≃ₗ[R] m.image R h :=
  m.changeCoords (Classical.choice (Frame.exists_frame inf_le_right))
    (Classical.choice (Frame.exists_frame (show toDual m.plane ≤ toDual U from h))) h R

theorem baseChange_pure (h : U ≤ m.plane) (r : R) (v : m.image ℤ h) (a : List (Space K V)) :
    (m.baseChange h R (r ⊗ₜ[ℤ] v)).val.val a = v.val.val a • r := by
  rw [baseChange,m.changeCoords_pure]
  rfl

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
