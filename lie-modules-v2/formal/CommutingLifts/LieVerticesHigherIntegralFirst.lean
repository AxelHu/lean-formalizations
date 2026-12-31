module

public import CommutingLifts.LieVerticesHigherSylow

/-!
# The unlocalized integral decomposition in first degree
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [AddCommGroup A]

theorem radical_of_squarefree {R : Type} [CommRing R] [Module R A]
    (ρ : Rep R G A) (n : ℕ) (h : Squarefree (AddMonoid.exponent (GroupH ρ (n+1)))) :
    ∀ x : GroupH ρ (n+1), (∏ p ∈ (Fintype.card G).primeFactors, p) • x = 0 := by
  apply AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp
  have he := prod_dvd_prod_of_subset _ _ (fun p => p)
    (Nat.primeFactors_mono (order_dvd ρ n) Fintype.card_ne_zero)
  rwa [Nat.prod_primeFactors_of_squarefree h] at he

variable [Module.Free ℤ A] [Module.Finite ℤ A] (ρ : Rep ℤ G A)

def first_of_squarefree (h : Squarefree (AddMonoid.exponent (GroupH ρ 1))) :
    GroupH ρ 1 ≃ₗ[ℤ] ((p : Primary.Index (Fintype.card G)) →
      Fin (Residue.difference p.val ρ) → ZMod p.val) :=
  let e := Primary.split _ (radical_of_squarefree ρ 0 h) Fintype.card_ne_zero
  let w (p : Primary.Index (Fintype.card G)) :=
    Residue.firstFactor p.val ρ (Primary.prime _ p) h
  e.trans (LinearEquiv.piCongrRight w)

/-- The integral application does not require constructing local charts. -/
def first_sylow (d : SylowDecompositions ρ) :
    GroupH ρ 1 ≃ₗ[ℤ] ((p : Primary.Index (Fintype.card G)) →
      Fin (Residue.difference p.val ρ) → ZMod p.val) :=
  first_of_squarefree ρ (squarefree_sylow ρ d 0)

end
end CommutingLifts.LieVertices.Higher
