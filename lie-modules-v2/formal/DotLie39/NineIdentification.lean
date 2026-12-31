import DotLie39.TriangularIdentification
import CommutingLifts.LieVerticesTableNine4

/-!
# 9-point table identification at characteristic 3
Original directional missing-marker tests; only actual label-row coverage
is an input to the identification theorem.
-/

namespace DotLie39

open CommutingLifts.LieVertices
open CommutingLifts.LieVertices.Packed
open CommutingLifts.LieVertices.Labels

def nineEntries : Fin 16 → Entry :=
  ![Tab9p3r9.u, Tab9p3r81.u, Tab9p3r72.u, Tab9p3r711.u, Tab9p3r63.u, Tab9p3r621.u, Tab9p3r54.u, Tab9p3r531.u, Tab9p3r522.u, Tab9p3r5211.u, Tab9p3r441.u, Tab9p3r432.u, Tab9p3r4311.u, Tab9p3r4221.u, Tab9p3r3321.u, Tab9p3r32211.u]

def nineRows : List (List ℕ) :=
  [[9], [8, 1], [7, 2], [7, 1, 1], [6, 3], [6, 2, 1], [5, 4], [5, 3, 1], [5, 2, 2], [5, 2, 1, 1], [4, 4, 1], [4, 3, 2], [4, 3, 1, 1], [4, 2, 2, 1], [3, 3, 2, 1], [3, 2, 2, 1, 1]]

theorem nineRows_entry (i : Fin 16) : (nineEntries i).rows = nineRows[i.val]! := by
  fin_cases i <;> rfl

theorem nine_correct (K : Type) [Field K] [CharP K 3] (i : Fin 16) :
    (nineEntries i).Correct K 9 := by
  fin_cases i
  · exact Tab9p3r9.ok K
  · exact Tab9p3r81.ok K
  · exact Tab9p3r72.ok K
  · exact Tab9p3r711.ok K
  · exact Tab9p3r63.ok K
  · exact Tab9p3r621.ok K
  · exact Tab9p3r54.ok K
  · exact Tab9p3r531.ok K
  · exact Tab9p3r522.ok K
  · exact Tab9p3r5211.ok K
  · exact Tab9p3r441.ok K
  · exact Tab9p3r432.ok K
  · exact Tab9p3r4311.ok K
  · exact Tab9p3r4221.ok K
  · exact Tab9p3r3321.ok K
  · exact Tab9p3r32211.ok K

set_option maxHeartbeats 1000000 in
theorem nine_suffix (i j : Fin 16) :
    possible 9 (nineEntries i).profile (nineEntries j).rows = true → i ≤ j := by
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 1000000 in
theorem nine_distinct (i j : Fin 16) :
    i < j → distinct (nineEntries i) (nineEntries j) = true := by
  fin_cases i <;> fin_cases j <;> decide

theorem nineCoverIndex
    (hcover : ∀ μ : Shapes 9 3, rows μ ∈ nineRows) :
    ∀ μ : Shapes 9 3, ∃ i : Fin 16, rows μ = (nineEntries i).rows := by
  intro μ
  have h := hcover μ
  simp only [nineRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
  · exact ⟨5,h⟩
  · exact ⟨6,h⟩
  · exact ⟨7,h⟩
  · exact ⟨8,h⟩
  · exact ⟨9,h⟩
  · exact ⟨10,h⟩
  · exact ⟨11,h⟩
  · exact ⟨12,h⟩
  · exact ⟨13,h⟩
  · exact ⟨14,h⟩
  · exact ⟨15,h⟩

theorem nineIdentification (K : Type) [Field K] [CharP K 3]
    (hcover : ∀ μ : Shapes 9 3, rows μ ∈ nineRows) :
    ∃ e : Fin 16 ≃ Shapes 9 3, ∀ i,
      rows (e i) = (nineEntries i).rows ∧ Known K (nineEntries i) (e i) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact triangularIdentification nineEntries (nine_correct K)
    (nineCoverIndex hcover) nine_suffix nine_distinct

theorem nineUnique (K : Type) [Field K] [CharP K 3]
    (hcover : ∀ μ : Shapes 9 3, rows μ ∈ nineRows) :
    (∀ μ : Shapes 9 3, ∃! i : Fin 16, rows μ = (nineEntries i).rows) ∧
    (∀ i : Fin 16, ∃! μ : Shapes 9 3, rows μ = (nineEntries i).rows) ∧
    (∀ (i : Fin 16) (μ : Shapes 9 3), rows μ = (nineEntries i).rows →
      Known K (nineEntries i) μ) := by
  obtain ⟨e,he⟩ := nineIdentification K hcover
  exact identification_unique nineEntries e he

theorem nineDimensionRank (K : Type) [Field K] [CharP K 3]
    (hcover : ∀ μ : Shapes 9 3, rows μ ∈ nineRows)
    (i : Fin 16) (μ : Shapes 9 3) (hrow : rows μ = (nineEntries i).rows) :
    Module.finrank K (irreducible K μ) = (nineEntries i).size ∧
      count K μ = (nineEntries i).copies := by
  have h := (nineUnique K hcover).2.2 i μ hrow
  exact ⟨h.dim,h.mult⟩


end DotLie39
