import DotLie39.EightActual
import DotLie39.FiveActual
import DotLie39.NineActual
import DotLie39.OccurrenceCodes

/-!
# Numerical actual Green strata, without a supplied catalogue

The original theorem constructs the Catalogue.ListAt for every complete
actual decomposition and every eligible subgroup. Equal labels within the
stratum mean actual isomorphism; the positive rows are exactly the types.
-/
namespace DotLie39

open CommutingLifts LieVertices Labels Packed Actual Dynkin
open Flags.Partition
open scoped Classical

noncomputable section

variable {K ι : Type} [Field K] [Fintype ι] {N t p l k : ℕ}
    [Fact p.Prime] [CharP K p] {P : Subgroup (Sn N)}
    (D : Parts K (Sn N) (lie K N) ι)

theorem actual_table_stratum (hn : 1 ≤ N) (s : Supported P (Letter N) p)
    (ht : Nat.card (Index P (Letter N)) = t)
    (entry : Fin l → Entry)
    (he : ∃ e : Fin l ≃ Shapes t p, ∀ i, Known K (entry i) (e i))
    (hc : Fintype.card {i : Fin l // 0 < (entry i).copies} = k) :
    Fintype.card (D.Occurs P) = ∑ i, (entry i).copies ∧
      Nonempty (OccurrenceCode D P k) := by
  obtain ⟨B,b,a,ha,hgreen⟩ := all_labels p D hn s ht
  obtain ⟨e,h⟩ := he
  exact ⟨occurrence_total_by_table K a entry e h,
    ⟨code_of_label_table D a entry e h hc⟩⟩

end

theorem eight_positive_rows :
    Fintype.card {i : Fin 6 // 0 < (eightEntries i).copies} = 4 := by decide

section
variable {K ι : Type} [Field K] [Fintype ι] {N : ℕ} {P : Subgroup (Sn N)}
    (D : Parts K (Sn N) (lie K N) ι)

theorem eight_actual_stratum [CharP K 2] (hn : 1 ≤ N)
    (s : Supported P (Letter N) 2) (ht : Nat.card (Index P (Letter N)) = 8) :
    Fintype.card (D.Occurs P) = 15 ∧ Nonempty (OccurrenceCode D P 4) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h := actual_table_stratum D hn s ht eightEntries
    (by obtain ⟨e,he⟩ := eight_full_identification K; exact ⟨e,fun i => (he i).2⟩)
    eight_positive_rows
  have hn : (∑ i : Fin 6, (eightEntries i).copies) = 15 := by decide
  simpa only [hn] using h

theorem five_actual_stratum [CharP K 5] (hn : 1 ≤ N)
    (s : Supported P (Letter N) 5) (ht : Nat.card (Index P (Letter N)) = 5) :
    Fintype.card (D.Occurs P) = 3 ∧ Nonempty (OccurrenceCode D P 3) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := actual_table_stratum D hn s ht fiveEntries
    (by obtain ⟨e,he⟩ := five_full_identification K; exact ⟨e,fun i => (he i).2⟩)
    five_positive_rows
  have hn : (∑ i : Fin 6, (fiveEntries i).copies) = 3 := by decide
  simpa only [hn] using h

theorem nine_actual_stratum [CharP K 3] (hn : 1 ≤ N)
    (s : Supported P (Letter N) 3) (ht : Nat.card (Index P (Letter N)) = 9) :
    Fintype.card (D.Occurs P) = 105 ∧ Nonempty (OccurrenceCode D P 13) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := actual_table_stratum D hn s ht nineEntries
    (by obtain ⟨e,he⟩ := nine_full_identification K; exact ⟨e,fun i => (he i).2⟩)
    nine_positive_rows
  have hn : (∑ i : Fin 16, (nineEntries i).copies) = 105 := by decide
  simpa only [hn] using h

end

end DotLie39
