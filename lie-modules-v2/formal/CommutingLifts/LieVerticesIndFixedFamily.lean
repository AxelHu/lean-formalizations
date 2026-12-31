module

public import CommutingLifts.LieVerticesIndFixedInduction
public import CommutingLifts.LieVerticesIndFixedComponents

/-!
# Quotient coordinates of a family of induced representations
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G T A I : Type} [CommRing R] [Group G] [Group T]
    [AddCommGroup A] [Module R A] {ρ : Representation R G A}
    {V : I → Subgroup G} {M : I → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {σ : ∀ i, Representation R (V i) (M i)}
    (D : Higher.Components ρ (fun i => act (σ i))) (φ : G →* T) (hφ : Function.Surjective φ)

def components : Higher.Components (deflate ρ φ hφ) (fun i => act (down (σ i) φ)) where
  e := (fixedCoordinates D φ).trans
    (LinearEquiv.piCongrRight fun i => induction (σ i) φ hφ)
  move t x i := by
    change induction (σ i) φ hφ ((deflateComponents D φ hφ).e (deflate ρ φ hφ t x) i) = _
    rw [(deflateComponents D φ hφ).move]
    exact induction_move (σ i) φ hφ t _

theorem components_apply (x : invariants ρ φ) (i : I) (g : G) :
    (((components D φ hφ).e x i).val (φ g)).val = (D.e x.val i).val g :=
  induction_apply (σ i) φ hφ (coord D φ x i) g

theorem components_inverse (y : ∀ i, induced (down (σ i) φ)) (i : I) (g : G) :
    (D.e ((components D φ hφ).e.symm y).val i).val g = ((y i).val (φ g)).val := by
  rw [← components_apply D φ hφ,(components D φ hφ).e.apply_symm_apply]

end
end CommutingLifts.LieVertices.IndFixed
