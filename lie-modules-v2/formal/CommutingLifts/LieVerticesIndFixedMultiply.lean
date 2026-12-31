module

public import CommutingLifts.LieVerticesIndFixedCopies
public import CommutingLifts.LieVerticesIndFixedCondense

/-!
# Kernel invariants of a restriction with multiplicities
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
    {m : I → ℕ} (D : Higher.InducedCopies ρ σ m) (φ : G →* T) (hφ : Function.Surjective φ)
variable {e : I → ℕ} {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {τ : ∀ i, Representation R ((V i).map φ) (N i)}
    (C : ∀ i, Higher.Components (down (σ i) φ) (fun _ : Fin (e i) => τ i))

/-- Multiply the original multiplicity by the number of quotient labels
contributed by a single summand. Distinct original labels stay separate. -/
def multiplyPositive
    (F : ∀ i, 0 < m i → Higher.Components (down (σ i) φ) (fun _ : Fin (e i) => τ i)) :
    Higher.InducedCopies (deflate ρ φ hφ) τ (fun i => m i * e i) :=
  condense (σ := fun i => act (τ i)) m e
    (copies (I := (i : I) × Fin (m i)) (V := fun j => V j.1)
      (M := fun j => M j.1) (σ := fun j => σ j.1) (e := fun j => e j.1)
      (N := fun j => N j.1) (τ := fun j => τ j.1) D φ hφ
      (fun j => F j.1 (Nat.zero_lt_of_lt j.2.isLt)))

/-- Specialization to a decomposition given uniformly for all labels. -/
def multiply : Higher.InducedCopies (deflate ρ φ hφ) τ (fun i => m i * e i) :=
  multiplyPositive D φ hφ (fun i _ => C i)

theorem multiply_read (x : invariants ρ φ) (i : I) (k : Fin (m i)) (l : Fin (e i)) (g : G) :
    ((multiply D φ hφ C).e x ⟨i,finProdFinEquiv (k,l)⟩).val (φ g) =
      (C i).e ⟨(D.e x.val ⟨i,k⟩).val g,fixed_value (σ i) φ (coord D φ x ⟨i,k⟩) g⟩ l := by
  rw [multiply,multiplyPositive,condense_apply]
  exact copies_read (I := (i : I) × Fin (m i)) (V := fun j => V j.1)
    (M := fun j => M j.1) (σ := fun j => σ j.1) (e := fun j => e j.1)
    (N := fun j => N j.1) (τ := fun j => τ j.1) D φ hφ (fun j => C j.1) x ⟨i,k⟩ l g

end
end CommutingLifts.LieVertices.IndFixed
