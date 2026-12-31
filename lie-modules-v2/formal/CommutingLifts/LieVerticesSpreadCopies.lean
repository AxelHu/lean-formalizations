module
public import CommutingLifts.LieVerticesSpreadAffine
public import CommutingLifts.LieVerticesSpreadCover

/-!
# Extension of scalars preserves all affine summands, with their given labels and multiplicities.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Norms Deflation
namespace Spread

variable {J I : Type} [Group J] [Fintype J] [Fintype I] {p : ℕ} [Fact p.Prime]
    {Q : I → Subgroup J} (h : ∀ i, Source.Elementary (Q i) p) {m : I → ℕ}
    {A B R : Type} [CommRing R] [Nontrivial R] [Algebra (Zp p) R]
    [AddCommGroup A] [Module (Zp p) A] [AddCommGroup B] [Module R B]
    [Module (Zp p) B] [IsScalarTower (Zp p) R B]
    {ρ : Higher.Rep (Zp p) J A} {σ : Higher.Rep R J B} {a : A →ₗ[Zp p] B}
    (ha : IsBaseChange R a) (hm : ∀ t x, a (ρ t x) = σ t (a x))

def carry (ha : IsBaseChange R a) (hm : ∀ t x, a (ρ t x) = σ t (a x))
    (D : LieLattice.copies h (Zp p) ρ m) : LieLattice.copies h R σ m :=
  MapInduce.baseCopies (P := Q) (σ := fun i => (h i).translation (Zp p))
    (τ := fun i => (h i).translation R) (b := fun i => (h i).extend R)
    D ha (fun i => (h i).extend_base R) hm (fun i => (h i).extend_move R)

include ha hm in
theorem transport (d : SupportedCopies (R := Zp p) p ρ) : SupportedCopies (R := R) p σ := by
  obtain ⟨I,fi,Q,h,m,⟨D⟩⟩ := d
  exact ⟨I,fi,Q,h,m,⟨carry h ha hm D⟩⟩

end Spread

end LieVertices

end
end CommutingLifts
