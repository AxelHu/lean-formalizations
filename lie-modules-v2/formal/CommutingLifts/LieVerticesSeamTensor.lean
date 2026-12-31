module
public import CommutingLifts.LieVerticesSeamCoordinates
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# A canonical tensor decomposition indexed by the complements of an element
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

/-- A block indexed by a single complement. -/
abbrev Piece (K : Type) [Field K] (y : Complement l z r) :=
  H K l y.val ⊗[K] H K y.val r

def block (K : Type) [Field K] (y : Complement l z r)
    (a : (A y).Single (t y)) (b : (B y).Single (n-t y)) :
    Piece K y ≃ₗ[K] ((A y).cells × (B y).cells → K) :=
  (TensorProduct.comm K _ _).trans <|
    (TensorProduct.congr ((B y).coordinates K b) ((A y).coordinates K a)).trans <|
    (TensorProduct.piScalarRight K K _ _).trans (LinearEquiv.curry K K _ _).symm

theorem block_tmul (y : Complement l z r)
    (f : H K l y.val) (g : H K y.val r) (x : (A y).cells) (v : (B y).cells) :
    block A B K y (ha y) (hb y) (f ⊗ₜ[K] g) (x,v) =
      (A y).coordinates K (ha y) f x * (B y).coordinates K (hb y) g v := by
  simp only [block, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    TensorProduct.congr_tmul, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  rfl

def assembly (K : Type) [Field K]
    (a : ∀ y, (A y).Single (t y)) (b : ∀ y, (B y).Single (n-t y)) :
    (∀ y : Complement l z r, Piece K y) ≃ₗ[K] H K l r :=
  (LinearEquiv.piCongrRight fun y => block A B K y (a y) (b y)).trans <|
    (LinearEquiv.piCurry K (fun y (_ : (A y).cells × (B y).cells) => K)).symm.trans <|
    (LinearEquiv.funCongrLeft K K (factors hl hr anti A B)).symm.trans
      ((glue hl hr anti A B).coordinates K (concentration hl hr anti A B t a b)).symm

theorem assembly_single (y : Complement l z r) (f : H K l y.val) (g : H K y.val r) :
    assembly hl hr anti A B K ha hb (Pi.single y (f ⊗ₜ[K] g)) = pair f g := by
  apply ((glue hl hr anti A B).coordinates K (concentration hl hr anti A B t ha hb)).injective
  apply (LinearEquiv.funCongrLeft K K (factors hl hr anti A B)).injective
  simp only [assembly,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  funext ⟨a,x,v⟩
  change block A B K a (ha a) (hb a)
      ((Pi.single y (f ⊗ₜ[K] g) : ∀ w, Piece K w) a) (x,v) =
    (glue hl hr anti A B).coordinates K _ (pair f g) (combine hl hr anti A B ⟨a,x,v⟩)
  by_cases e : y = a
  · subst a
    rw [Pi.single_eq_same,block_tmul,at_joint]
  · rw [Pi.single_eq_of_ne (Ne.symm e),map_zero,off_joint hl hr anti A B ha hb e]
    rfl

end Complement
end Flags

end LieVertices

end
end CommutingLifts
