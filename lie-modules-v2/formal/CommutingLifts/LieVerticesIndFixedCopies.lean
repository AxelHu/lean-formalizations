module

public import CommutingLifts.LieVerticesIndFixedFamily
public import CommutingLifts.LieVerticesIndFixedDistribute
public import CommutingLifts.LieVerticesIndFixedFlatten

/-!
# The multiplicities contributed by each quotient label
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
variable {e : I → ℕ} {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {τ : ∀ i, Representation R ((V i).map φ) (N i)}
    (C : ∀ i, Higher.Components (down (σ i) φ) (fun _ : Fin (e i) => τ i))

def copies : Higher.InducedCopies (deflate ρ φ hφ) τ e :=
  flatten (J := fun i => Fin (e i))
    (N := fun i _ => ↥(induced (τ i))) (τ := fun i _ => act (τ i))
    (components D φ hφ) (fun i => distribute (C i))

theorem copies_apply (x : invariants ρ φ) (i : I) (j : Fin (e i)) (g : G) :
    ((copies D φ hφ C).e x ⟨i,j⟩).val (φ g) =
      (C i).e (((components D φ hφ).e x i).val (φ g)) j := rfl

theorem copies_read (x : invariants ρ φ) (i : I) (j : Fin (e i)) (g : G) :
    ((copies D φ hφ C).e x ⟨i,j⟩).val (φ g) =
      (C i).e ⟨(D.e x.val i).val g,fixed_value (σ i) φ (coord D φ x i) g⟩ j := by
  rw [copies_apply]
  exact congrArg (fun y => (C i).e y j) (Subtype.ext (components_apply D φ hφ x i g))

end
end CommutingLifts.LieVertices.IndFixed
