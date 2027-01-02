import BZObstruction

/-! # Maximal tight blocks cover the whole input at the selected cost -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

variable {ι : Type} {r : Finset ι → ℕ} {A B S T : Finset ι} {i : ι}

theorem block_strict (w : Width r) (hs : Free r S)
    (a : Block r S A) (b : Block r S B) (h : A ≠ B) :
    r A + r B < r (A ∪ B) := by
  have hd := block_disjoint w hs a b h
  have hc := card_union_of_disjoint hd
  have hu := union_subset a.1.1 b.1.1
  rw [a.1.2.2,b.1.2.2,← hc]
  apply lt_of_le_of_ne (hs hu)
  intro he
  have ht : Tight r S (A ∪ B) := ⟨hu,a.1.2.1.mono subset_union_left,he.symm⟩
  exact h ((a.2 ht subset_union_left).trans (b.2 ht subset_union_right).symm)

theorem singleton_tight (w : Width r) (h : i ∈ S) : Tight r S {i} :=
  ⟨singleton_subset_iff.mpr h,singleton_nonempty i,by rw [w.unit,card_singleton]⟩

theorem block_cover (w : Width r) (hs : Free r S)
    (full : ∀ i ∈ T, i ∉ S → ¬ Free r (insert i S)) (hi : i ∈ T) :
    ∃ B, Block r S B ∧ r (insert i B) = r B := by
  by_cases hin : i ∈ S
  · obtain ⟨B,hb,h⟩ := block_above (singleton_tight w hin)
    exact ⟨B,hb,by rw [insert_eq_of_mem (singleton_subset_iff.mp h)]⟩
  obtain ⟨A,ha,he⟩ := obstruction w hs (full i hi hin)
  obtain ⟨B,hb,h⟩ := block_above ha
  exact ⟨B,hb,same_span w ha.2.1 h he⟩

def blocks (r : Finset ι → ℕ) (S : Finset ι) : Finset (Finset ι) :=
  S.powerset.filter (Block r S)

@[simp] theorem mem_blocks : A ∈ blocks r S ↔ Block r S A := by
  exact ⟨fun h => (mem_filter.mp h).2,fun ha =>
    mem_filter.mpr ⟨mem_powerset.mpr ha.1.1,ha⟩⟩

theorem block_union (w : Width r) (S : Finset ι) :
    (blocks r S).biUnion id = S := by
  refine Subset.antisymm (biUnion_subset.mpr fun _ h => (mem_blocks.mp h).1.1) ?_
  intro j hj
  obtain ⟨B,hb,h⟩ := block_above (singleton_tight w hj)
  exact mem_biUnion.mpr ⟨B,mem_blocks.mpr hb,singleton_subset_iff.mp h⟩

theorem block_cost (w : Width r) (hs : Free r S) {F : Finset (Finset ι)}
    (hf : F ⊆ blocks r S) : ∑ A ∈ F, r A = (F.biUnion id).card := by
  have hd : (↑F : Set (Finset ι)).PairwiseDisjoint id :=
    fun _ ha _ hb h => block_disjoint w hs (mem_blocks.mp (hf ha)) (mem_blocks.mp (hf hb)) h
  rw [card_biUnion hd]
  exact sum_congr rfl fun _ ha => (mem_blocks.mp (hf ha)).1.2.2

theorem block_budget (w : Width r) (hs : Free r S) {F : Finset (Finset ι)}
    (hf : F ⊆ blocks r S) : ∑ A ∈ F, r A ≤ r (F.biUnion id) := by
  rw [block_cost w hs hf]
  exact hs (biUnion_subset.mpr fun _ h => (mem_blocks.mp (hf h)).1.1)

end BoxRank
