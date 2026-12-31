import DotLie39.TriangularIdentification
import CommutingLifts.LieVerticesTableEight

/-!
# Eight-point table identification at characteristic two

Only the combinatorial coverage of actual Shapes 8 2 is supplied.
All witness labels, ranks and separation are the original checked
table entries, with their rows recovered by triangular identification.
-/

namespace DotLie39

open CommutingLifts.LieVertices
open CommutingLifts.LieVertices.Packed
open CommutingLifts.LieVertices.Labels

def eightEntries : Fin 6 → Entry :=
  ![Tab8p2r8.u, Tab8p2r71.u, Tab8p2r62.u,
    Tab8p2r53.u, Tab8p2r521.u, Tab8p2r431.u]

def eightRows : List (List ℕ) :=
  [[8], [7,1], [6,2], [5,3], [5,2,1], [4,3,1]]

theorem eightRows_entry (i : Fin 6) : (eightEntries i).rows = eightRows[i.val]! := by
  fin_cases i <;> rfl

theorem eight_correct (K : Type) [Field K] [CharP K 2] (i : Fin 6) :
    (eightEntries i).Correct K 8 := by
  fin_cases i
  · exact Tab8p2r8.ok K
  · exact Tab8p2r71.ok K
  · exact Tab8p2r62.ok K
  · exact Tab8p2r53.ok K
  · exact Tab8p2r521.ok K
  · exact Tab8p2r431.ok K

theorem eight_suffix (i j : Fin 6) :
    possible 8 (eightEntries i).profile (eightEntries j).rows = true → i ≤ j := by
  fin_cases i <;> fin_cases j <;> decide

theorem eight_distinct (i j : Fin 6) :
    i < j → distinct (eightEntries i) (eightEntries j) = true := by
  fin_cases i <;> fin_cases j <;> decide

theorem eightCoverIndex
    (hcover : ∀ μ : Shapes 8 2, rows μ ∈ eightRows) :
    ∀ μ : Shapes 8 2, ∃ i : Fin 6, rows μ = (eightEntries i).rows := by
  intro μ
  have h := hcover μ
  simp only [eightRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
  · exact ⟨5,h⟩

/-- The original six checked entries bijectively identify
the actual six regular labels, given only label-row coverage. -/
theorem eightIdentification (K : Type) [Field K] [CharP K 2]
    (hcover : ∀ μ : Shapes 8 2, rows μ ∈ eightRows) :
    ∃ e : Fin 6 ≃ Shapes 8 2, ∀ i,
      rows (e i) = (eightEntries i).rows ∧ Known K (eightEntries i) (e i) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact triangularIdentification eightEntries (eight_correct K)
    (eightCoverIndex hcover) eight_suffix eight_distinct

/-- Every actual label has a unique matching row; every row
has exactly one actual label. All matching pairs carry the
original witness data in Known. -/
theorem eightUnique (K : Type) [Field K] [CharP K 2]
    (hcover : ∀ μ : Shapes 8 2, rows μ ∈ eightRows) :
    (∀ μ : Shapes 8 2, ∃! i : Fin 6, rows μ = (eightEntries i).rows) ∧
    (∀ i : Fin 6, ∃! μ : Shapes 8 2, rows μ = (eightEntries i).rows) ∧
    (∀ (i : Fin 6) (μ : Shapes 8 2), rows μ = (eightEntries i).rows →
      Known K (eightEntries i) μ) := by
  obtain ⟨e,he⟩ := eightIdentification K hcover
  exact identification_unique eightEntries e he

/-- Dimension and actual Dynkin rank attach to the unique
table row, not an assumed row label. -/
theorem eightDimensionRank (K : Type) [Field K] [CharP K 2]
    (hcover : ∀ μ : Shapes 8 2, rows μ ∈ eightRows)
    (i : Fin 6) (μ : Shapes 8 2) (hrow : rows μ = (eightEntries i).rows) :
    Module.finrank K (irreducible K μ) = (eightEntries i).size ∧
      count K μ = (eightEntries i).copies := by
  have h := (eightUnique K hcover).2.2 i μ hrow
  exact ⟨h.dim,h.mult⟩


end DotLie39
