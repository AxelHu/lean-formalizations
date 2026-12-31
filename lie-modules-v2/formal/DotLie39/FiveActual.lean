import DotLie39.ShapeEnumeration
import DotLie39.FiveIdentification
import DotLie39.RankReadout

/-!
# Actual degree-5 characteristic-5 partition table

All 6 rows are recovered from the original certified entries. The
partition enumeration and triangular identification are proved, not
assumed. The numerical ranks read the original irreducibles and Dynkin
operator; the integral-matrix readout and labelled catalogue use them
without re-running matrix certificate searches.
-/
namespace DotLie39

open CommutingLifts LieVertices Labels Packed
open Module
open scoped Classical Matrix

noncomputable section

local instance fivePrimeFact : Fact (Nat.Prime 5) := ⟨by decide⟩

def fiveDimensions : Fin 6 → ℕ := ![1,3,5,3,5,1]
def fiveCopies : Fin 6 → ℕ := ![0,0,1,1,1,0]

theorem five_numerical_entries (i : Fin 6) :
    (fiveEntries i).size = fiveDimensions i ∧
    (fiveEntries i).copies = fiveCopies i := by
  fin_cases i <;> decide

theorem five_full_identification (K : Type) [Field K] [CharP K 5] :
    ∃ e : Fin 6 ≃ Shapes 5 5, ∀ i,
      rows (e i) = (fiveEntries i).rows ∧ Known K (fiveEntries i) (e i) :=
  fiveIdentification K (fun u => rows_five_five u)

/-- The exact table, including the actual row lengths and both original
representation-theoretic values, with a true bijection of labels. -/
theorem five_actual_table (K : Type) [Field K] [CharP K 5] :
    ∃ e : Fin 6 ≃ Shapes 5 5, ∀ i,
      rows (e i) = fiveRows[i.val]! ∧
      finrank K (irreducible K (e i)) = fiveDimensions i ∧
      count K (e i) = fiveCopies i := by
  obtain ⟨e,he⟩ := five_full_identification K
  exact ⟨e,fun i => ⟨(he i).1.trans (fiveRows_entry i),
    (he i).2.dim.trans (five_numerical_entries i).1,
    (he i).2.mult.trans (five_numerical_entries i).2⟩⟩

/-- Both directions of exact uniqueness, with all numerical values. -/
theorem five_actual_unique (K : Type) [Field K] [CharP K 5] :
    (∀ μ : Shapes 5 5, ∃! i : Fin 6,
      rows μ = fiveRows[i.val]! ∧
      finrank K (irreducible K μ) = fiveDimensions i ∧
      count K μ = fiveCopies i) ∧
    (∀ i : Fin 6, ∃! μ : Shapes 5 5,
      rows μ = fiveRows[i.val]! ∧
      finrank K (irreducible K μ) = fiveDimensions i ∧
      count K μ = fiveCopies i) := by
  obtain ⟨e,he⟩ := five_full_identification K
  have hu := identification_unique fiveEntries e he
  have num (i : Fin 6) (μ : Shapes 5 5) (hrow : rows μ = (fiveEntries i).rows) :
      rows μ = fiveRows[i.val]! ∧
      finrank K (irreducible K μ) = fiveDimensions i ∧ count K μ = fiveCopies i := by
    have h := hu.2.2 i μ hrow
    exact ⟨hrow.trans (fiveRows_entry i), h.dim.trans (five_numerical_entries i).1,
      h.mult.trans (five_numerical_entries i).2⟩
  refine ⟨?_,?_⟩
  · intro μ
    obtain ⟨i,hi,huniq⟩ := hu.1 μ
    exact ⟨i,num i μ hi,fun j hj=> huniq j (hj.1.trans (fiveRows_entry j).symm)⟩
  · intro i
    obtain ⟨μ,hμ,huniq⟩ := hu.2.1 i
    exact ⟨μ,num i μ hμ,fun ν hν=> huniq ν (hν.1.trans (fiveRows_entry i).symm)⟩

theorem five_actual_integer_matrix_table (K : Type) [Field K] [CharP K 5] :
    ∃ e : Fin 6 ≃ Shapes 5 5, ∀ i,
      rows (e i) = fiveRows[i.val]! ∧
      (gram (K := K) 5 5 (e i)).rank = fiveDimensions i ∧
      (paired (K := K) 5 5 (e i)).rank = fiveCopies i := by
  obtain ⟨e,he⟩ := five_actual_table K
  exact ⟨e,fun i=>⟨(he i).1,(gram_eq_dimension K (e i)).trans (he i).2.1,
    (paired_eq_count K (e i)).trans (he i).2.2⟩⟩

/-- The number of positively occurring rows in the literal certified table. -/
theorem five_positive_rows :
    Fintype.card {i : Fin 6 // 0 < (fiveEntries i).copies} = 3 := by
  decide

open Actual Dynkin Flags.Partition

variable {K ι : Type} [Field K] [CharP K 5] [Fintype ι] {N : ℕ}
    {P : Subgroup (Sn N)} {d : Parts K (Sn N) (lie K N) ι}

theorem five_actual_catalogue (a : Catalogue.ListAt 5 P d) :
    ∃ e : Fin 6 ≃ Shapes 5 5,
      (∀ i, rows (e i) = fiveRows[i.val]! ∧
        finrank K (irreducible K (e i)) = fiveDimensions i ∧
        Fintype.card {j : d.Occurs P // name 5 a j = e i} = fiveCopies i) ∧
      Fintype.card (d.Occurs P) = 3 := by
  obtain ⟨e,he⟩ := five_full_identification K
  refine ⟨e,fun i => ⟨(he i).1.trans (fiveRows_entry i),
    (he i).2.dim.trans (five_numerical_entries i).1,
    (occurrence_each_by_table K a fiveEntries e (fun j => (he j).2) i).trans
      (five_numerical_entries i).2⟩,?_⟩
  rw [occurrence_total_by_table K a fiveEntries e (fun j => (he j).2)]
  decide


end
end DotLie39
