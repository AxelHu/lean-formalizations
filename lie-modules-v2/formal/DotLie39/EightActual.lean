import DotLie39.ShapeEnumeration
import DotLie39.EightIdentification
import DotLie39.RankReadout

/-!
# Actual degree-eight characteristic-two partition table

All six rows are recovered from the original certified entries. The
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

local instance eightPrimeFact : Fact (Nat.Prime 2) := ⟨by decide⟩

def eightDimensions : Fin 6 → ℕ := ![1,6,14,8,64,40]
def eightCopies : Fin 6 → ℕ := ![0,0,2,1,8,4]

theorem eight_numerical_entries (i : Fin 6) :
    (eightEntries i).size = eightDimensions i ∧
    (eightEntries i).copies = eightCopies i := by
  fin_cases i <;> decide

theorem eight_full_identification (K : Type) [Field K] [CharP K 2] :
    ∃ e : Fin 6 ≃ Shapes 8 2, ∀ i,
      rows (e i) = (eightEntries i).rows ∧ Known K (eightEntries i) (e i) :=
  eightIdentification K (fun u => rows_eight_two u)

/-- The exact table, including the actual row lengths and both original
representation-theoretic values, with a true bijection of labels. -/
theorem eight_actual_table (K : Type) [Field K] [CharP K 2] :
    ∃ e : Fin 6 ≃ Shapes 8 2, ∀ i,
      rows (e i) = eightRows[i.val]! ∧
      finrank K (irreducible K (e i)) = eightDimensions i ∧
      count K (e i) = eightCopies i := by
  obtain ⟨e,he⟩ := eight_full_identification K
  exact ⟨e,fun i => ⟨(he i).1.trans (eightRows_entry i),
    (he i).2.dim.trans (eight_numerical_entries i).1,
    (he i).2.mult.trans (eight_numerical_entries i).2⟩⟩

/-- Both directions of exact uniqueness, with all numerical values. -/
theorem eight_actual_unique (K : Type) [Field K] [CharP K 2] :
    (∀ μ : Shapes 8 2, ∃! i : Fin 6,
      rows μ = eightRows[i.val]! ∧
      finrank K (irreducible K μ) = eightDimensions i ∧
      count K μ = eightCopies i) ∧
    (∀ i : Fin 6, ∃! μ : Shapes 8 2,
      rows μ = eightRows[i.val]! ∧
      finrank K (irreducible K μ) = eightDimensions i ∧
      count K μ = eightCopies i) := by
  obtain ⟨e,he⟩ := eight_full_identification K
  have hu := identification_unique eightEntries e he
  have num (i : Fin 6) (μ : Shapes 8 2) (hrow : rows μ = (eightEntries i).rows) :
      rows μ = eightRows[i.val]! ∧
      finrank K (irreducible K μ) = eightDimensions i ∧ count K μ = eightCopies i := by
    have h := hu.2.2 i μ hrow
    exact ⟨hrow.trans (eightRows_entry i), h.dim.trans (eight_numerical_entries i).1,
      h.mult.trans (eight_numerical_entries i).2⟩
  refine ⟨?_,?_⟩
  · intro μ
    obtain ⟨i,hi,huniq⟩ := hu.1 μ
    exact ⟨i,num i μ hi,fun j hj=> huniq j (hj.1.trans (eightRows_entry j).symm)⟩
  · intro i
    obtain ⟨μ,hμ,huniq⟩ := hu.2.1 i
    exact ⟨μ,num i μ hμ,fun ν hν=> huniq ν (hν.1.trans (eightRows_entry i).symm)⟩

theorem eight_actual_integer_matrix_table (K : Type) [Field K] [CharP K 2] :
    ∃ e : Fin 6 ≃ Shapes 8 2, ∀ i,
      rows (e i) = eightRows[i.val]! ∧
      (gram (K := K) 2 8 (e i)).rank = eightDimensions i ∧
      (paired (K := K) 2 8 (e i)).rank = eightCopies i := by
  obtain ⟨e,he⟩ := eight_actual_table K
  exact ⟨e,fun i=>⟨(he i).1,(gram_eq_dimension K (e i)).trans (he i).2.1,
    (paired_eq_count K (e i)).trans (he i).2.2⟩⟩

open Actual Dynkin Flags.Partition

variable {K ι : Type} [Field K] [CharP K 2] [Fintype ι] {N : ℕ}
    {P : Subgroup (Sn N)} {d : Parts K (Sn N) (lie K N) ι}

theorem eight_actual_catalogue (a : Catalogue.ListAt 8 P d) :
    ∃ e : Fin 6 ≃ Shapes 8 2,
      (∀ i, rows (e i) = eightRows[i.val]! ∧
        finrank K (irreducible K (e i)) = eightDimensions i ∧
        Fintype.card {j : d.Occurs P // name 2 a j = e i} = eightCopies i) ∧
      Fintype.card (d.Occurs P) = 15 := by
  obtain ⟨e,he⟩ := eight_full_identification K
  refine ⟨e,fun i => ⟨(he i).1.trans (eightRows_entry i),
    (he i).2.dim.trans (eight_numerical_entries i).1,
    (occurrence_each_by_table K a eightEntries e (fun j => (he j).2) i).trans
      (eight_numerical_entries i).2⟩,?_⟩
  rw [occurrence_total_by_table K a eightEntries e (fun j => (he j).2)]
  decide

end
end DotLie39
