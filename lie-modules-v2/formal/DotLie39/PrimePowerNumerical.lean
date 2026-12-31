import DotLie39.ActualStrata
import DotLie39.PrimePowerLayers

/-!
# Exact nonprojective occurrence and isomorphism-type counts for L16,L25,L27

The theorem takes the original module's arbitrary complete indecomposable
decomposition, not a supplied candidate catalogue or a supplied set of
vertices. A globally surjective class code with true module-isomorphism
fibres is stronger than just counting a list of suggested labels.
-/
namespace DotLie39

open CommutingLifts LieVertices Actual Dynkin
open Small.Selected
open scoped Classical

noncomputable section

variable {K ι : Type} [Field K] [Fintype ι] {p d : ℕ}
    [Fact p.Prime] [CharP K p] {D : Parts K (Sn (p^d)) (lie K (p^d)) ι}

theorem layer_one (L : PrimePowerLayers K D) (i : Fin d) (hi : p^i.val = 1) :
    Fintype.card (D.Occurs (L.Q i)) = 1 ∧ Nonempty (OccurrenceCode D (L.Q i) 1) :=
  ⟨L.regular_once i hi,⟨code_small D (L.Q i) 1 (L.regular_once i hi) (by decide)⟩⟩

theorem layer_empty (L : PrimePowerLayers K D) (i : Fin d)
    (hi : p^i.val ≤ 4) (hd : p ∣ p^i.val) :
    Fintype.card (D.Occurs (L.Q i)) = 0 ∧ Nonempty (OccurrenceCode D (L.Q i) 0) := by
  let _ := L.thin_empty i hi hd
  have h : Fintype.card (D.Occurs (L.Q i)) = 0 := Fintype.card_eq_zero
  exact ⟨h,⟨code_small D (L.Q i) 0 h (by decide)⟩⟩

theorem layer_numerical_total (L : PrimePowerLayers K D) (v m : Fin d → ℕ)
    (h : ∀ i, Fintype.card (D.Occurs (L.Q i)) = v i ∧
      Nonempty (OccurrenceCode D (L.Q i) (m i))) :
    Fintype.card (Nonprojects D) = ∑ i, v i ∧
      Nonempty (GlobalCode D (∑ i, m i)) := by
  refine ⟨?_,⟨glue_occurrence_codes D L.Q L.nonbot L.order_injective L.covers m
    (fun i => Classical.choice (h i).2)⟩⟩
  exact L.total.trans (Finset.sum_congr rfl (fun i _ => (h i).1))

end

section
variable {K ι : Type} [Field K] [Fintype ι]

/-- In degree 16, characteristic 2, the projective-free part has
sixteen actual occurrences and exactly five isomorphism types. -/
theorem sixteen_nonprojective_counts [CharP K 2]
    (D : Parts K (Sn (2^4)) (lie K (2^4)) ι) :
    Fintype.card (Small.Selected.Nonprojects D) = 16 ∧ Nonempty (GlobalCode D 5) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let L := primePowerLayers (p := 2) (d := 4) K D
  let v : Fin 4 → ℕ := ![1,0,0,15]
  let m : Fin 4 → ℕ := ![1,0,0,4]
  have h (i : Fin 4) : Fintype.card (D.Occurs (L.Q i)) = v i ∧
      Nonempty (OccurrenceCode D (L.Q i) (m i)) := by
    fin_cases i
    · exact layer_one L _ (by decide)
    · exact layer_empty L _ (by decide) (by decide)
    · exact layer_empty L _ (by decide) (by decide)
    · exact eight_actual_stratum D (by decide) (L.supported _) (L.index _)
  have H := layer_numerical_total L v m h
  have hv : (∑ i, v i) = 16 := by decide
  have hm : (∑ i, m i) = 5 := by decide
  simpa only [hv,hm] using H

/-- In degree 25, characteristic 5, the projective-free part has
four actual occurrences, all of distinct isomorphism types. -/
theorem twentyfive_nonprojective_counts [CharP K 5]
    (D : Parts K (Sn (5^2)) (lie K (5^2)) ι) :
    Fintype.card (Small.Selected.Nonprojects D) = 4 ∧ Nonempty (GlobalCode D 4) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let L := primePowerLayers (p := 5) (d := 2) K D
  let v : Fin 2 → ℕ := ![1,3]
  let m := v
  have h (i : Fin 2) : Fintype.card (D.Occurs (L.Q i)) = v i ∧
      Nonempty (OccurrenceCode D (L.Q i) (m i)) := by
    fin_cases i
    · exact layer_one L _ (by decide)
    · exact five_actual_stratum D (by decide) (L.supported _) (L.index _)
  have H := layer_numerical_total L v m h
  have hv : (∑ i, v i) = 4 := by decide
  have hm : (∑ i, m i) = 4 := by decide
  simpa only [hv,hm] using H

/-- In degree 27, characteristic 3, the projective-free part has
106 actual occurrences and exactly fourteen isomorphism types. -/
theorem twentyseven_nonprojective_counts [CharP K 3]
    (D : Parts K (Sn (3^3)) (lie K (3^3)) ι) :
    Fintype.card (Small.Selected.Nonprojects D) = 106 ∧ Nonempty (GlobalCode D 14) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let L := primePowerLayers (p := 3) (d := 3) K D
  let v : Fin 3 → ℕ := ![1,0,105]
  let m : Fin 3 → ℕ := ![1,0,13]
  have h (i : Fin 3) : Fintype.card (D.Occurs (L.Q i)) = v i ∧
      Nonempty (OccurrenceCode D (L.Q i) (m i)) := by
    fin_cases i
    · exact layer_one L _ (by decide)
    · exact layer_empty L _ (by decide) (by decide)
    · exact nine_actual_stratum D (by decide) (L.supported _) (L.index _)
  have H := layer_numerical_total L v m h
  have hv : (∑ i, v i) = 106 := by decide
  have hm : (∑ i, m i) = 14 := by decide
  simpa only [hv,hm] using H

end
end DotLie39
