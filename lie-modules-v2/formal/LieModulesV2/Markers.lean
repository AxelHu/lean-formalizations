import DotLie39.GlobalClassCount

/-!
# Directional tests on the named simple modules

Indices are zero based. The column heights of a partition are encoded
by a list of depths, restarting at zero in each column. We check this
encoding against the actual rows, including in every tied pair.
-/
namespace LieModulesV2
open CommutingLifts LieVertices Labels Packed DotLie39 Module

noncomputable section

/-- Column j has one box in each row of length greater than j. -/
def columnDepths (r : List ℕ) : Profile :=
  (List.range (r.headD 0)).flatMap fun j =>
    List.range (r.countP fun s => j < s)

variable {n p b : ℕ} (K : Type) [Field K]

/-- All and only the pairs tied on both numeric invariants, with the
nonvanishing test attached to the later simple in each such pair. -/
def Directional (n p : ℕ) (u : Fin b → Entry) (pairs : List (Fin b × Fin b)) : Prop :=
  ∃ e : Fin b ≃ Shapes n p,
    (∀ i, rows (e i) = (u i).rows ∧
      marked K (e i) (columnDepths (rows (e i)))) ∧
    (∀ i j, (i,j) ∈ pairs ↔ i < j ∧
      finrank K (irreducible K (e i)) = finrank K (irreducible K (e j)) ∧
      count K (e i) = count K (e j)) ∧
    (∀ i j, (i,j) ∈ pairs → ¬ marked K (e i) (columnDepths (rows (e j))))

theorem directional_of_known (u : Fin b → Entry) (d r : Fin b → ℕ)
    (pairs : List (Fin b × Fin b))
    (hu : ∃ e : Fin b ≃ Shapes n p, ∀ i,
      rows (e i) = (u i).rows ∧ Known K (u i) (e i))
    (hn : ∀ i, (u i).size = d i ∧ (u i).copies = r i)
    (hd : ∀ i j, i < j → distinct (u i) (u j) = true)
    (hc : ∀ i, columnDepths (u i).rows = (u i).profile)
    (ht : ∀ i j, (i,j) ∈ pairs ↔ i < j ∧ d i = d j ∧ r i = r j) :
    Directional K n p u pairs := by
  obtain ⟨e,he⟩ := hu
  have hcol (i) : columnDepths (rows (e i)) = (u i).profile := by
    rw [(he i).1, hc]
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(he i).1, (hcol i).symm ▸ (he i).2.on⟩
  · intro i j
    rw [(he i).2.dim, (he j).2.dim, (he i).2.mult, (he j).2.mult,
      (hn i).1, (hn j).1, (hn i).2, (hn j).2]
    exact ht i j
  · intro i j hij
    obtain ⟨hlt,hdim,hrank⟩ := (ht i j).mp hij
    rw [hcol]
    apply (he i).2.off
    rcases of_decide_eq_true (hd i j hlt) with h|h|h
    · exact (h ((hn i).1.trans (hdim.trans (hn j).1.symm))).elim
    · exact (h ((hn i).2.trans (hrank.trans (hn j).2.symm))).elim
    · exact h

def fiveTies : List (Fin 6 × Fin 6) := [(0,5), (2,4)]
def nineTies : List (Fin 16 × Fin 16) := [(0,6), (2,12), (3,11), (7,15), (9,13)]

set_option maxHeartbeats 1500000 in
theorem five_directional [CharP K 5] : Directional K 5 5 fiveEntries fiveTies := by
  apply directional_of_known K fiveEntries fiveDimensions fiveCopies fiveTies
    (five_full_identification K) five_numerical_entries five_distinct
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 1500000 in
theorem eight_directional [CharP K 2] : Directional K 8 2 eightEntries [] := by
  apply directional_of_known K eightEntries eightDimensions eightCopies []
    (eight_full_identification K) eight_numerical_entries eight_distinct
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 1500000 in
theorem nine_directional [CharP K 3] : Directional K 9 3 nineEntries nineTies := by
  apply directional_of_known K nineEntries nineDimensions nineCopies nineTies
    (nine_full_identification K) nine_numerical_entries nine_distinct
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

end
end LieModulesV2
