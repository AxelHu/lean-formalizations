module

public import CommutingLifts.LieVerticesSmithElement

/-!
# Saturation of the integral Lie lattice

The integral regular image is saturated by the field-independent
rank of the actual Dynkin ideal. This avoids a second integral
straightening argument.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Submodule MonoidAlgebra Dynkin

variable {G : Type} [Group G]

abbrev ideal {R : Type} [CommRing R] (w : A R G) : Submodule R (A R G) := (right w).range

theorem ideal_eq {R : Type} [CommRing R] (w : A R G) :
    ideal w = (span (A R G) {w} : Submodule (A R G) (A R G)).restrictScalars R := by
  ext z
  change (∃ x, x * w = z) ↔ z ∈ span (A R G) {w}
  exact mem_span_singleton.symm

abbrev integralLie (n : ℕ) := ideal (element ℤ n)

variable {n : ℕ}

theorem lattice_rank (hn : 1 ≤ n) :
    finrank ℤ (integralLie n) = (n-1).factorial := by
  obtain ⟨r,s⟩ := (integralLie n).smithNormalForm (MonoidAlgebra.basis (Sn n) ℤ)
  have h := rank_char_zero s (group_extension ℚ _) (cast_intertwines ℚ n)
  rw [finrank_eq_card_basis s.bN,Fintype.card_fin,← h,right_rank ℚ hn]

theorem lattice_saturated (hn : 1 ≤ n) : Saturated (integralLie n) := by
  obtain ⟨r,s⟩ := (integralLie n).smithNormalForm (MonoidAlgebra.basis (Sn n) ℤ)
  apply saturated_of_primes s
  intro K hK
  have h := (lattice_rank hn).symm
  rw [finrank_eq_card_basis s.bN,Fintype.card_fin] at h
  rw [← rank_reduced (group_extension K _) s (cast_intertwines K n),right_rank K hn]
  exact h

theorem lattice_factors (hn : 1 ≤ n) {ι : Type} [Fintype ι] {r : ℕ}
    (s : Basis.SmithNormalForm (integralLie n) ι r) :
    r = (n-1).factorial ∧ ∀ i, (s.a i).natAbs = 1 := by
  have h := lattice_rank hn
  rw [finrank_eq_card_basis s.bN,Fintype.card_fin] at h
  exact ⟨h,(one_iff s).mp (lattice_saturated hn)⟩

end
end CommutingLifts.LieVertices.Smith
