module

public import CommutingLifts.LieVerticesSmallTable
public import CommutingLifts.LieVerticesSmallOccurrences

/-!
# From a row of occurrences to the two degree tests

The input for one row is an actual complete decomposition of the
corresponding smaller Lie ideal with an equivalence on projective
occurrences. No uniqueness, cardinality or indecomposability
information is assumed about the row.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Actual Module

def Row (K : Type) [Field K] (t : ℕ) (X : Type) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (d : Parts K (Sn t) (lie K t) κ),
    Nonempty (d.Projects ≃ X)

namespace Row

variable {K X : Type} [Field K] {t : ℕ}

theorem present (h : Row K t X) : Nonempty X ↔ HasProjective (lie K t) := by
  obtain ⟨κ,f,d,⟨e⟩⟩ := h
  exact e.nonempty_congr.symm.trans (project_occurs d)

theorem one [Fintype X] (h : Row K t X) (hp : Projective (GroupRing K t) (lie K t)) :
    Fintype.card X = 1 ↔ Indecomposable (GroupRing K t) (lie K t) := by
  obtain ⟨κ,f,d,⟨e⟩⟩ := h
  rw [← Fintype.card_congr e,project_one d hp]

theorem top_present (h : Row K t X) (p : ℕ) [Fact p.Prime] [CharP K p]
    (ht : 1 ≤ t) (hd : ¬p ∣ t) : Nonempty X :=
  h.present.mpr ((has_projective_iff K p ht).mpr (.inl hd))

theorem top_one [Fintype X] (h : Row K t X) (p : ℕ) [Fact p.Prime] [CharP K p]
    (ht : 1 ≤ t) (hd : ¬p ∣ t) : Fintype.card X = 1 ↔ t ≤ 3 :=
  (h.one ((projective_iff K p ht).mpr hd)).trans (indecomposable_of_not_dvd_iff K p ht hd)

theorem lower_present (h : Row K t X) (p : ℕ) [Fact p.Prime] [CharP K p]
    (ht : 1 ≤ t) (hd : p ∣ t) : Nonempty X ↔ 5 ≤ t :=
  h.present.trans (has_projective_of_dvd_iff K p ht hd)

end Row

theorem sigma_one {τ : Type} [Fintype τ] (X : τ → Type) [∀ i, Fintype (X i)]
    (a : τ) (h : Nonempty (X a)) :
    Fintype.card (Σ i, X i) = 1 ↔ Fintype.card (X a) = 1 ∧ ∀ i, i ≠ a → ¬Nonempty (X i) := by
  rw [Fintype.card_eq_one_iff,Fintype.card_eq_one_iff]
  obtain ⟨x⟩ := h
  constructor
  · rintro ⟨z,hz⟩
    have he (w : Σ i, X i) : w = ⟨a,x⟩ := (hz w).trans (hz _).symm
    refine ⟨⟨x,fun y => ?_⟩,?_⟩
    · exact eq_of_heq (Sigma.mk.inj (he ⟨a,y⟩)).2
    · rintro i hi ⟨y⟩
      exact hi (congrArg Sigma.fst (he ⟨i,y⟩))
  · rintro ⟨⟨u,hu⟩,h'⟩
    refine ⟨⟨a,u⟩,?_⟩
    rintro ⟨i,y⟩
    by_cases hi : i = a
    · subst i
      exact congrArg (Sigma.mk a) (hu y)
    · exact (h' i hi ⟨y⟩).elim

end
end CommutingLifts.LieVertices.Small
