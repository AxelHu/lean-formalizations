module
public import CommutingLifts.LieVerticesIntegralDecomposition
public import CommutingLifts.LieVerticesHigherAffineSequence

/-!
# Passing from individual summands to the cohomological restriction functor.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Higher.PrimeLine
namespace Higher.Components

variable {R G I A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {P : I → Subgroup G} {ρ : Rep R G A} {σ : ∀ i, Rep R (P i) (N i)}

def expand (R : Type) [CommRing R] (N : I → Type) [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (N i)] :
    ((i : I) → N i) ≃ₗ[R] ((j : Σ _ : I, Fin 1) → N j.1) where
  toFun f j := f j.1
  invFun f i := f ⟨i,0⟩
  left_inv _ := rfl
  right_inv f := by
    funext ⟨i,k⟩
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def once (D : Components ρ (fun i => Norms.act (σ i))) :
    InducedCopies ρ σ (fun _ => 1) where
  e := D.e.trans (expand R _)
  move g x i := D.move g x i.1

theorem listed [Finite I] (D : Components ρ (fun i => Norms.act (σ i)))
    {B : Type} [CommGroup B] [Fintype B] {a : I → ℕ}
    (h : ∀ i, Listed B (σ i) (a i)) : ByRestriction B ρ :=
  ByRestriction.ofCopies (once D) h

end Higher.Components

end LieVertices

end
end CommutingLifts
