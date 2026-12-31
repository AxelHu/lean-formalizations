module
public import CommutingLifts.LieVerticesSingleAffine

/-!
# A retract keeps a bounded number of the original induced affine factors.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module Smith Higher
open scoped Source.Elementary
namespace LieLattice

variable {G : Type} [Group G] [Fintype G] {P : Subgroup G} {p : ℕ} [Fact p.Prime]
    (grp : IsPGroup p G)

include grp in
theorem field_test (h : Source.Elementary P p) (K : Type) [Field K] [CharP K p] :
    isLocal (h.translation K) := by
  exact LocalSplit.field _ (field_single grp h K)

variable {R I A M : Type} [CommRing R] [Fintype I] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] {ρ : Rep R G A} {τ : Rep R G M}
    {Q : I → Subgroup G} (h : ∀ i, Source.Elementary (Q i) p) {m : I → ℕ}

def copies (h : ∀ i, Source.Elementary (Q i) p) (R : Type) [CommRing R]
    {A : Type} [AddCommGroup A] [Module R A] (ρ : Rep R G A) (m : I → ℕ) :=
  InducedCopies ρ (fun i => (h i).translation R) m

theorem bounded (D : copies h R ρ m) (ins : M →ₗ[R] A) (ret : A →ₗ[R] M)
    (hi : ins ∈ MapLift.hom τ ρ) (hr : ret ∈ MapLift.hom ρ τ)
    (hs : ∀ x, ret (ins x) = x) (hl : ∀ i, isLocal ((h i).translation R)) :
    ∃ k : I → ℕ, k ≤ m ∧ Nonempty (copies h R τ k) :=
  LocalSplit.bounded (σ := fun i => (h i).translation R) D ins ret hi hr hs
    (fun i _ => hl i)

end LieLattice

end LieVertices

end
end CommutingLifts
