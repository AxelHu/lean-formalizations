import BZMean
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset

/-! # Unit cells with integer enclosing widths -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

variable {ι : Type} {r : Finset ι → ℕ} {A B S T : Finset ι} {i : ι}

/-- The width need only be submodular on overlapping index sets. -/
structure Width (r : Finset ι → ℕ) : Prop where
  unit : ∀ j, r {j} = 1
  mono : ∀ ⦃K L⦄, K ⊆ L → r K ≤ r L
  meet : ∀ ⦃K L⦄, (K ∩ L).Nonempty → r (K ∪ L) + r (K ∩ L) ≤ r K + r L

def Free (r : Finset ι → ℕ) (S : Finset ι) : Prop :=
  ∀ ⦃A⦄, A ⊆ S → A.card ≤ r A

def Tight (r : Finset ι → ℕ) (S A : Finset ι) : Prop :=
  A ⊆ S ∧ A.Nonempty ∧ r A = A.card

def Block (r : Finset ι → ℕ) (S A : Finset ι) : Prop :=
  Tight r S A ∧ ∀ ⦃B⦄, Tight r S B → A ⊆ B → A = B

theorem free_exists (r : Finset ι → ℕ) (T : Finset ι) :
    ∃ S ⊆ T, Free r S ∧ ∀ i ∈ T, i ∉ S → ¬ Free r (insert i S) := by
  let F := T.powerset.filter (Free r)
  have hf : Free r ∅ := by
    intro A h
    simp [subset_empty.mp h]
  have he : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),hf⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image F card he
  obtain ⟨ht,hs⟩ := mem_filter.mp hS
  have hst := mem_powerset.mp ht
  refine ⟨S,hst,hs,?_⟩
  intro i hi hn h
  have hc := hmax (insert i S)
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hst),h⟩)
  rw [card_insert_of_notMem hn] at hc
  omega

theorem block_above (ha : Tight r S A) :
    ∃ B, Block r S B ∧ A ⊆ B := by
  let F := S.powerset.filter fun K => Tight r S K ∧ A ⊆ K
  have he : F.Nonempty := ⟨A,mem_filter.mpr
    ⟨mem_powerset.mpr ha.1, ha, Subset.rfl⟩⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image F card he
  obtain ⟨_,hb,hab⟩ := mem_filter.mp hB
  refine ⟨B,⟨hb,?_⟩,hab⟩
  intro K hk hbk
  exact eq_of_subset_of_card_le hbk
    (hmax K (mem_filter.mpr ⟨mem_powerset.mpr hk.1,hk,hab.trans hbk⟩))

end BoxRank
