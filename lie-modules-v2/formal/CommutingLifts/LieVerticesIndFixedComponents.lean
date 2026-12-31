module

public import CommutingLifts.LieVerticesIndFixedAction

/-!
# Kernel invariants of equivariant coordinate systems
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G T A I : Type} [CommRing R] [Group G] [Group T]
    [AddCommGroup A] [Module R A] {ρ : Representation R G A}
    {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {σ : ∀ i, Representation R G (M i)} (D : Higher.Components ρ σ)
    (φ : G →* T) (hφ : Function.Surjective φ)

def coord (x : invariants ρ φ) (i : I) : invariants (σ i) φ :=
  ⟨D.e x.val i,by
    intro k
    change σ i k.val (D.e x.val i) = D.e x.val i
    rw [← D.move k.val]
    exact congrArg (fun y => D.e y i) (x.property k)⟩

def join (y : ∀ i, invariants (σ i) φ) : invariants ρ φ :=
  ⟨D.e.symm (fun i => (y i).val),by
    intro k
    apply D.e.injective
    change D.e (ρ k.val (D.e.symm _)) = D.e (D.e.symm _)
    funext i
    rw [D.move,D.e.apply_symm_apply]
    exact (y i).property k⟩

def fixedCoordinates : invariants ρ φ ≃ₗ[R] (∀ i, invariants (σ i) φ) where
  toFun x := coord D φ x
  invFun y := join D φ y
  left_inv x := Subtype.ext (D.e.symm_apply_apply x.val)
  right_inv y := funext fun i => Subtype.ext
    (congrFun (D.e.apply_symm_apply (fun i => (y i).val)) i)
  map_add' x y := funext fun i => Subtype.ext (congrFun (map_add D.e x.val y.val) i)
  map_smul' r x := funext fun i => Subtype.ext (congrFun (map_smul D.e r x.val) i)

def deflateComponents :
    Higher.Components (deflate ρ φ hφ) (fun i => deflate (σ i) φ hφ) where
  e := fixedCoordinates D φ
  move t x i := by
    obtain ⟨g,rfl⟩ := hφ t
    apply Subtype.ext
    change D.e (deflate ρ φ hφ (φ g) x).val i =
      (deflate (σ i) φ hφ (φ g) (coord D φ x i)).val
    rw [deflate_move,deflate_move]
    exact D.move g x.val i

end
end CommutingLifts.LieVertices.IndFixed
