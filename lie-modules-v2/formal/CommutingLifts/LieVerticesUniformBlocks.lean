module
public import CommutingLifts.LieVerticesSeamTensor

/-!
# A uniform model for all tensor factors in a complement split
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags
open Cut

variable {D : Type} [Lattice D] [Fintype D] {l z r : D} {K : Type} [Field K]

namespace Complement

variable (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Complement l z r, y.val ≤ t.val → y = t)
    (A : ∀ y : Complement l z r, Rule l y.val)
    (B : ∀ y : Complement l z r, Rule y.val r)

variable {t : Complement l z r → ℤ} {n : ℤ}
    (ha : ∀ y, (A y).Single (t y)) (hb : ∀ y, (B y).Single (n-t y))

open scoped TensorProduct

variable {U V : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

def factorsMap (a : ∀ y : Complement l z r, U ≃ₗ[K] H K l y.val)
    (b : ∀ y : Complement l z r, V ≃ₗ[K] H K y.val r) :
    (Complement l z r → U ⊗[K] V) ≃ₗ[K] (∀ y : Complement l z r, Piece K y) :=
  LinearEquiv.piCongrRight (fun y => TensorProduct.congr (a y) (b y))

theorem factors_single (a : ∀ y : Complement l z r, U ≃ₗ[K] H K l y.val)
    (b : ∀ y : Complement l z r, V ≃ₗ[K] H K y.val r)
    (y : Complement l z r) (x : U) (v : V) :
    factorsMap a b (Pi.single y (x ⊗ₜ[K] v)) =
      Pi.single y ((a y x) ⊗ₜ[K] (b y v)) := by
  funext i
  change TensorProduct.congr (a i) (b i)
    ((Pi.single y (x ⊗ₜ[K] v) : Complement l z r → U ⊗[K] V) i) = _
  by_cases h : i = y
  · subst i
    simp only [Pi.single_eq_same, TensorProduct.congr_tmul]
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

include hl hr anti ha hb in
theorem uniform (a : ∀ y : Complement l z r, U ≃ₗ[K] H K l y.val)
    (b : ∀ y : Complement l z r, V ≃ₗ[K] H K y.val r) :
    ∃ e : (Complement l z r → U ⊗[K] V) ≃ₗ[K] H K l r,
      ∀ y x v, e (Pi.single y (x ⊗ₜ[K] v)) = pair (a y x) (b y v) := by
  refine ⟨(factorsMap a b).trans (assembly hl hr anti A B K ha hb),?_⟩
  intro y x v
  rw [LinearEquiv.trans_apply,factors_single,assembly_single]

end Complement
end Flags

end LieVertices

end
end CommutingLifts
