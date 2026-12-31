import DotLie39.TriangularIdentification
import CommutingLifts.LieVerticesTableFive

/-!
# 5-point table identification at characteristic 5
Original directional missing-marker tests; only actual label-row coverage
is an input to the identification theorem.
-/

namespace DotLie39

open CommutingLifts.LieVertices
open CommutingLifts.LieVertices.Packed
open CommutingLifts.LieVertices.Labels

def fiveEntries : Fin 6 → Entry :=
  ![Tab5p5r5.u, Tab5p5r41.u, Tab5p5r32.u, Tab5p5r311.u, Tab5p5r221.u, Tab5p5r2111.u]

def fiveRows : List (List ℕ) :=
  [[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1]]

theorem fiveRows_entry (i : Fin 6) : (fiveEntries i).rows = fiveRows[i.val]! := by
  fin_cases i <;> rfl

theorem five_correct (K : Type) [Field K] [CharP K 5] (i : Fin 6) :
    (fiveEntries i).Correct K 5 := by
  fin_cases i
  · exact Tab5p5r5.ok K
  · exact Tab5p5r41.ok K
  · exact Tab5p5r32.ok K
  · exact Tab5p5r311.ok K
  · exact Tab5p5r221.ok K
  · exact Tab5p5r2111.ok K

set_option maxHeartbeats 1000000 in
theorem five_suffix (i j : Fin 6) :
    possible 5 (fiveEntries i).profile (fiveEntries j).rows = true → i ≤ j := by
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 1000000 in
theorem five_distinct (i j : Fin 6) :
    i < j → distinct (fiveEntries i) (fiveEntries j) = true := by
  fin_cases i <;> fin_cases j <;> decide

theorem fiveCoverIndex
    (hcover : ∀ μ : Shapes 5 5, rows μ ∈ fiveRows) :
    ∀ μ : Shapes 5 5, ∃ i : Fin 6, rows μ = (fiveEntries i).rows := by
  intro μ
  have h := hcover μ
  simp only [fiveRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
  · exact ⟨5,h⟩

theorem fiveIdentification (K : Type) [Field K] [CharP K 5]
    (hcover : ∀ μ : Shapes 5 5, rows μ ∈ fiveRows) :
    ∃ e : Fin 6 ≃ Shapes 5 5, ∀ i,
      rows (e i) = (fiveEntries i).rows ∧ Known K (fiveEntries i) (e i) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact triangularIdentification fiveEntries (five_correct K)
    (fiveCoverIndex hcover) five_suffix five_distinct

theorem fiveUnique (K : Type) [Field K] [CharP K 5]
    (hcover : ∀ μ : Shapes 5 5, rows μ ∈ fiveRows) :
    (∀ μ : Shapes 5 5, ∃! i : Fin 6, rows μ = (fiveEntries i).rows) ∧
    (∀ i : Fin 6, ∃! μ : Shapes 5 5, rows μ = (fiveEntries i).rows) ∧
    (∀ (i : Fin 6) (μ : Shapes 5 5), rows μ = (fiveEntries i).rows →
      Known K (fiveEntries i) μ) := by
  obtain ⟨e,he⟩ := fiveIdentification K hcover
  exact identification_unique fiveEntries e he

theorem fiveDimensionRank (K : Type) [Field K] [CharP K 5]
    (hcover : ∀ μ : Shapes 5 5, rows μ ∈ fiveRows)
    (i : Fin 6) (μ : Shapes 5 5) (hrow : rows μ = (fiveEntries i).rows) :
    Module.finrank K (irreducible K μ) = (fiveEntries i).size ∧
      count K μ = (fiveEntries i).copies := by
  have h := (fiveUnique K hcover).2.2 i μ hrow
  exact ⟨h.dim,h.mult⟩


end DotLie39
