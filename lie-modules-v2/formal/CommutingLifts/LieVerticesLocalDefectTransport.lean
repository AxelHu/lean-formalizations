module
public import CommutingLifts.LieVerticesLocalDefectSplit

/-!
# Transport of actual cokernels and their torsion along a pair of isomorphisms
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalDefect
noncomputable section

open Finset
open scoped Classical

open Module TensorProduct

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]

variable {B : Type} [AddCommGroup B] [Module R B]

theorem map_torsion (e : A ≃ₗ[R] B) :
    (Submodule.torsion R A).map e.toLinearMap = Submodule.torsion R B := by
  ext y
  rw [Submodule.mem_map_equiv,Submodule.mem_torsion_iff,Submodule.mem_torsion_iff]
  apply exists_congr
  intro a
  change a.val • e.symm y = 0 ↔ a.val • y = 0
  rw [← map_smul,map_eq_zero_iff _ e.symm.injective]

def torsionCongr (e : A ≃ₗ[R] B) :
    Submodule.torsion R A ≃ₗ[R] Submodule.torsion R B :=
  (e.submoduleMap _).trans (LinearEquiv.ofEq _ _ (map_torsion e))

variable (F : Module.End R A) (T : Module.End R B)

theorem map_image (l r : A ≃ₗ[R] B) (h : ∀ x, l (F x) = T (r x)) :
    F.range.map l.toLinearMap = T.range := by
  ext y
  rw [Submodule.mem_map_equiv]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨r x,by rw [← h,hx,l.apply_symm_apply]⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := r.surjective z
    exact ⟨x,by rw [← h,l.symm_apply_apply]⟩

def cokernelCongr (l r : A ≃ₗ[R] B) (h : ∀ x, l (F x) = T (r x)) :
    (A ⧸ F.range) ≃ₗ[R] (B ⧸ T.range) :=
  Submodule.Quotient.equiv _ _ l (map_image F T l r h)

end
end CommutingLifts.LieVertices.LocalDefect
