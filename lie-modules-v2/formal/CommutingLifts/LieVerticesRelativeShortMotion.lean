module
public import CommutingLifts.LieVerticesRelativeShortTensor

/-!
# Symmetries of the deleted-rank building and its tensor products
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {R A B I : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]


namespace Motion

variable (m : Motion E Y)

omit [Fintype P] in
theorem short (a : List P) : Short E Y (a.map m.perm) ↔ Short E Y a := by
  have hw := m.walk ⊥ a
  rw [map_bot] at hw
  exact ⟨fun h => ⟨hw.mp h.walk,by simpa using h.length⟩,
    fun h => ⟨hw.mpr h.walk,by simpa using h.length⟩⟩

theorem pull_short {f : List P → A} (hf : ShortCycle E Y f) :
    ShortCycle E Y (fun a => f (a.map m.perm)) := by
  constructor
  · exact fun a h => (m.short a).mp (hf.support h)
  · intro a b
    simp only [List.map_append,List.map_cons]
    exact (Equiv.sum_comp m.perm.toEquiv (fun z => f (a.map m.perm ++ z :: b.map m.perm))).trans
      (hf.panel _ _)

def pullShort (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] :
    truncated R A E Y ≃ₗ[R] truncated R A E Y where
  toFun f := ⟨fun a => f.val (a.map m.perm),m.pull_short f.property⟩
  invFun f := ⟨fun a => f.val (a.map m.perm.symm),m.inverse.pull_short f.property⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    change f.val ((a.map m.perm.symm).map m.perm) = f.val a
    simp [Function.comp_def]
  right_inv f := by
    apply Subtype.ext
    funext a
    change f.val ((a.map m.perm).map m.perm.symm) = f.val a
    simp [Function.comp_def]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open TensorProduct

theorem transport [Fintype I] (e : A ≃ₗ[R] (I → R))
    (v : A ≃ₗ[R] A) (z : A ⊗[R] truncated R R E Y) :
    shortTensor E Y e (TensorProduct.congr v (m.pullShort R R) z) =
      shortCoeffs E Y v (m.pullShort R A (shortTensor E Y e z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul u f =>
    apply Subtype.ext
    funext a
    rw [TensorProduct.congr_tmul,shortTensor_pure,shortCoeffs_at]
    change f.val (a.map m.perm) • v u = v ((shortTensor E Y e (u ⊗ₜ[R] f)).val (a.map m.perm))
    rw [shortTensor_pure,map_smul]

end Motion

end
end CommutingLifts.LieVertices.Relative
