module
public import CommutingLifts.LieVerticesIntegralTriangular

/-!
# Clearing all matched lower coordinates by a unique chain
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Flags.Integral

variable {D : Type} [PartialOrder D] {l m r : D}

variable (R : Type) [CommRing R]

section
variable {I J : Type} (f : I → J) (hf : Function.Injective f)

def place : (I → R) →ₗ[R] (J → R) where
  toFun x := Function.extend f x 0
  map_add' := by
    intro x y
    funext j
    by_cases h : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := h
      rw [Pi.add_apply,hf.extend_apply,hf.extend_apply,hf.extend_apply,Pi.add_apply]
    · rw [Pi.add_apply,Function.extend_apply' _ _ j h,Function.extend_apply' _ _ j h,
        Function.extend_apply' _ _ j h,Pi.zero_apply,add_zero]
  map_smul' := by
    intro c x
    funext j
    by_cases h : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := h
      rw [RingHom.id_apply,Pi.smul_apply,hf.extend_apply,hf.extend_apply,Pi.smul_apply]
    · rw [RingHom.id_apply,Pi.smul_apply,Function.extend_apply' _ _ j h,
        Function.extend_apply' _ _ j h,Pi.zero_apply,smul_zero]

theorem place_at (x : I → R) (i : I) : place R f hf x (f i) = x i :=
  hf.extend_apply _ _ _

theorem place_else (x : I → R) {j : J} (hj : j ∉ Set.range f) :
    place R f hf x j = 0 :=
  Function.extend_apply' _ _ j hj

theorem place_eq (x : J → R) (hx : ∀ j, j ∉ Set.range f → x j = 0) :
    place R f hf (x ∘ f) = x := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    exact place_at R f hf _ i
  · rw [place_else _ _ _ _ hj,hx j hj]

end

variable (a : Rule l r) [Fintype D]

def lows : (Chain l r → R) →ₗ[R] (Low a → R) := LinearMap.funLeft R R Subtype.val

def high : (Low a → R) →ₗ[R] (Chain l r → R) := place R a.mate a.injective

omit [Fintype D] in
theorem high_at (x : Low a → R) (i : Low a) : high R a x (a.mate i) = x i :=
  place_at _ _ _ _ _

omit [Fintype D] in
theorem high_else (x : Low a → R) {y : Chain l r} (h : y ∉ Set.range a.mate) :
    high R a x y = 0 := place_else _ _ _ _ h

theorem high_boundary (x : Low a → R) :
    lows R a (d R l r (high R a x)) = (minor R a).mulVecLin x := by
  funext i
  change ∑ y, (coefficient i.val y : R) * high R a x y =
    ∑ j : Low a, (coefficient i.val (a.mate j) : R) * x j
  symm
  apply Fintype.sum_of_injective a.mate a.injective
  · intro y hy
    rw [high_else R a x hy,mul_zero]
  · intro j
    rw [high_at]

def homotopy : Module.End R (Chain l r → R) :=
  (high R a).comp ((minor R a)⁻¹.mulVecLin.comp (lows R a))

theorem clear (x : Chain l r → R) : lows R a (d R l r (homotopy R a x)) = lows R a x := by
  simp only [homotopy,LinearMap.comp_apply,high_boundary,Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (minor_det R a),Matrix.one_mulVec]

theorem high_unique (x : Chain l r → R) (h : ∀ i, i ∉ Set.range a.mate → x i = 0) :
    homotopy R a (d R l r x) = x := by
  have hx : high R a (x ∘ a.mate) = x := place_eq _ _ _ _ h
  rw [← hx]
  simp only [homotopy,LinearMap.comp_apply,high_boundary,Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (minor_det R a),Matrix.one_mulVec]

end Flags.Integral

end LieVertices

end
end CommutingLifts
