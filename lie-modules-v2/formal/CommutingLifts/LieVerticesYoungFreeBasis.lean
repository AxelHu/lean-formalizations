module

public import CommutingLifts.LieVerticesYoungFreeStep
public import CommutingLifts.LieVerticesYoungAlphabet

/-!
# A finite choice of coordinates that works over every coefficient ring
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical TensorProduct

variable {A D R : Type} [CommRing R] {w : A → Multiset D} {α β : Multiset D} {x : A} {N : ℕ}

/-- The finite index type is determined before the coefficient ring is chosen.
It is built by adjoining one coordinate precisely at pivots of weight α. -/
theorem universal_coordinates (hw : Positive w) (hf : (bounded w N).Finite) (hα : α.card ≤ N) :
    ∃ I : Type, Finite I ∧ ∀ (R : Type) [CommRing R],
      Nonempty (freePiece R w α ≃ₗ[R] (I → R)) := by
  refine elimination N (fun {_} f => ∃ I : Type, Finite I ∧ ∀ (R : Type) [CommRing R],
      Nonempty (freePiece R f α ≃ₗ[R] (I → R))) ?_ ?_ w hw hf
  · intro T f _ _ ht
    refine ⟨Empty,inferInstance,?_⟩
    intro R _
    have hs : Subsingleton (freePiece R f α) := by
      constructor
      intro u v
      exact Subtype.ext ((free_empty ht ((free_mem _).mp u.property) hα).trans
        (free_empty ht ((free_mem _).mp v.property) hα).symm)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  intro T f hpos hfin y _ ih
  obtain ⟨I,hI,e⟩ := ih
  by_cases h : f y = α
  · refine ⟨Option I,inferInstance,?_⟩
    intro R _
    obtain ⟨b⟩ := e R
    let c := LinearEquiv.piOptionEquivProd R (M := fun _ : Option I => R)
    exact ⟨(freeTake R hpos hfin hα h).symm.trans
      (((LinearEquiv.refl R R).prodCongr b).trans c.symm)⟩
  refine ⟨I,hI,?_⟩
  intro R _
  obtain ⟨b⟩ := e R
  exact ⟨(freeSkip R hpos hfin hα h).symm.trans b⟩

theorem free_rank_independent (R S : Type) [CommRing R] [CommRing S]
    [Nontrivial R] [Nontrivial S] (hw : Positive w) (hf : (bounded w N).Finite)
    (hα : α.card ≤ N) :
    finrank R (freePiece R w α) = finrank S (freePiece S w α) := by
  obtain ⟨I,hI,e⟩ := universal_coordinates hw hf hα
  let := Fintype.ofFinite I
  obtain ⟨b⟩ := e R
  obtain ⟨c⟩ := e S
  rw [b.finrank_eq,c.finrank_eq,finrank_pi,finrank_pi]

/-- Rank in mathlib's quotient definition of the free Lie algebra agrees with witt. -/
theorem witt_free [Finite A] (R : Type) [CommRing R] [Nontrivial R] (α : Multiset A) :
    witt α = finrank R (freePiece R singleWeight α) := by
  have h := single_bounded A α.card
  rw [witt,← (freeEquiv ℚ (single_positive A) h (le_refl α.card)).finrank_eq]
  exact free_rank_independent ℚ R (single_positive A) h le_rfl

theorem witt_integral [Finite A] (α : Multiset A) :
    witt α = finrank ℤ (freePiece ℤ singleWeight α) := witt_free ℤ α

theorem witt_ordinary [Finite A] (R : Type) [CommRing R] [Nontrivial R] (α : Multiset A) :
    witt α = finrank R (ordinary R singleWeight α) := by
  rw [witt_free R]
  exact (freeEquiv R (single_positive A) (single_bounded A α.card) le_rfl).finrank_eq

end
end CommutingLifts.LieVertices.Young
