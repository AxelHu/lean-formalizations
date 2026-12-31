module
public import CommutingLifts.LieVerticesLabelsExhaust
public import CommutingLifts.LieVerticesPolytabloidMultiplicity

/-!
# From bounded multiplicities in a partition to a regular tabloid shape.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module Dynkin Polytabloid
namespace Labels

variable {n p : ℕ} (u v : Shapes n p)

def rows := u.val.parts.sort (· ≥ ·)

theorem parts : (↑(rows u) : Multiset ℕ) = u.val.parts := Multiset.sort_eq _ _

theorem rows_sum : (rows u).sum = n := by
  have he := u.val.parts_sum
  rw [← parts u] at he
  exact he

theorem rows_sorted : (rows u).SortedGE :=
  List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)

theorem rows_pos (i : Fin (rows u).length) : 0 < (rows u).get i := by
  apply u.val.parts_pos
  rw [← parts u]
  exact List.get_mem _ _

theorem rows_injective : Function.Injective (rows (n := n) (p := p)) := by
  intro x y h
  apply Subtype.ext
  rw [Nat.Partition.ext_iff,← parts x,← parts y,h]

abbrev shape := Tableau.ofList (rows u) (rows_sum u)

variable [Fact p.Prime]

theorem regular : (shape u).Regular p := by
  intro i _
  change Fintype.card {j : Fin (rows u).length // (rows u).get j = i} < p
  rw [Fintype.card_subtype,← List.count_ofFn,List.ofFn_get]
  rw [← Multiset.coe_count,parts]
  by_cases h : i ∈ u.val.parts
  · exact (mem_filter.mp u.property).2 i h
  · rw [Multiset.count_eq_zero.mpr h]
    exact (Fact.out : Nat.Prime p).pos

end Labels

end LieVertices

end
end CommutingLifts
