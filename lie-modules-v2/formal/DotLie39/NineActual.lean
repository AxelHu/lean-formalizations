import DotLie39.ShapeEnumeration
import DotLie39.NineIdentification
import DotLie39.RankReadout

/-!
# Actual degree-9 characteristic-3 partition table

All 16 rows are recovered from the original certified entries. The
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

local instance ninePrimeFact : Fact (Nat.Prime 3) := ⟨by decide⟩

def nineDimensions : Fin 16 → ℕ := ![1,7,27,21,41,35,1,162,35,189,7,21,27,189,41,162]
def nineCopies : Fin 16 → ℕ := ![0,0,3,2,5,3,0,18,4,21,1,2,3,21,4,18]

theorem nine_numerical_entries (i : Fin 16) :
    (nineEntries i).size = nineDimensions i ∧
    (nineEntries i).copies = nineCopies i := by
  fin_cases i <;> decide

theorem nine_full_identification (K : Type) [Field K] [CharP K 3] :
    ∃ e : Fin 16 ≃ Shapes 9 3, ∀ i,
      rows (e i) = (nineEntries i).rows ∧ Known K (nineEntries i) (e i) :=
  nineIdentification K (fun u => rows_nine_three u)

/-- The exact table, including the actual row lengths and both original
representation-theoretic values, with a true bijection of labels. -/
theorem nine_actual_table (K : Type) [Field K] [CharP K 3] :
    ∃ e : Fin 16 ≃ Shapes 9 3, ∀ i,
      rows (e i) = nineRows[i.val]! ∧
      finrank K (irreducible K (e i)) = nineDimensions i ∧
      count K (e i) = nineCopies i := by
  obtain ⟨e,he⟩ := nine_full_identification K
  exact ⟨e,fun i => ⟨(he i).1.trans (nineRows_entry i),
    (he i).2.dim.trans (nine_numerical_entries i).1,
    (he i).2.mult.trans (nine_numerical_entries i).2⟩⟩

/-- Both directions of exact uniqueness, with all numerical values. -/
theorem nine_actual_unique (K : Type) [Field K] [CharP K 3] :
    (∀ μ : Shapes 9 3, ∃! i : Fin 16,
      rows μ = nineRows[i.val]! ∧
      finrank K (irreducible K μ) = nineDimensions i ∧
      count K μ = nineCopies i) ∧
    (∀ i : Fin 16, ∃! μ : Shapes 9 3,
      rows μ = nineRows[i.val]! ∧
      finrank K (irreducible K μ) = nineDimensions i ∧
      count K μ = nineCopies i) := by
  obtain ⟨e,he⟩ := nine_full_identification K
  have hu := identification_unique nineEntries e he
  have num (i : Fin 16) (μ : Shapes 9 3) (hrow : rows μ = (nineEntries i).rows) :
      rows μ = nineRows[i.val]! ∧
      finrank K (irreducible K μ) = nineDimensions i ∧ count K μ = nineCopies i := by
    have h := hu.2.2 i μ hrow
    exact ⟨hrow.trans (nineRows_entry i), h.dim.trans (nine_numerical_entries i).1,
      h.mult.trans (nine_numerical_entries i).2⟩
  refine ⟨?_,?_⟩
  · intro μ
    obtain ⟨i,hi,huniq⟩ := hu.1 μ
    exact ⟨i,num i μ hi,fun j hj=> huniq j (hj.1.trans (nineRows_entry j).symm)⟩
  · intro i
    obtain ⟨μ,hμ,huniq⟩ := hu.2.1 i
    exact ⟨μ,num i μ hμ,fun ν hν=> huniq ν (hν.1.trans (nineRows_entry i).symm)⟩

theorem nine_actual_integer_matrix_table (K : Type) [Field K] [CharP K 3] :
    ∃ e : Fin 16 ≃ Shapes 9 3, ∀ i,
      rows (e i) = nineRows[i.val]! ∧
      (gram (K := K) 3 9 (e i)).rank = nineDimensions i ∧
      (paired (K := K) 3 9 (e i)).rank = nineCopies i := by
  obtain ⟨e,he⟩ := nine_actual_table K
  exact ⟨e,fun i=>⟨(he i).1,(gram_eq_dimension K (e i)).trans (he i).2.1,
    (paired_eq_count K (e i)).trans (he i).2.2⟩⟩

/-- The number of positively occurring rows in the literal certified table. -/
theorem nine_positive_rows :
    Fintype.card {i : Fin 16 // 0 < (nineEntries i).copies} = 13 := by
  decide

open Actual Dynkin Flags.Partition

variable {K ι : Type} [Field K] [CharP K 3] [Fintype ι] {N : ℕ}
    {P : Subgroup (Sn N)} {d : Parts K (Sn N) (lie K N) ι}

theorem nine_actual_catalogue (a : Catalogue.ListAt 9 P d) :
    ∃ e : Fin 16 ≃ Shapes 9 3,
      (∀ i, rows (e i) = nineRows[i.val]! ∧
        finrank K (irreducible K (e i)) = nineDimensions i ∧
        Fintype.card {j : d.Occurs P // name 3 a j = e i} = nineCopies i) ∧
      Fintype.card (d.Occurs P) = 105 := by
  obtain ⟨e,he⟩ := nine_full_identification K
  refine ⟨e,fun i => ⟨(he i).1.trans (nineRows_entry i),
    (he i).2.dim.trans (nine_numerical_entries i).1,
    (occurrence_each_by_table K a nineEntries e (fun j => (he j).2) i).trans
      (nine_numerical_entries i).2⟩,?_⟩
  rw [occurrence_total_by_table K a nineEntries e (fun j => (he j).2)]
  decide


end
end DotLie39
