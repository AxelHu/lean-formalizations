import BZMean

/-! # An exclusive coordinate observed across a translated shared part -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

/-- A translated strip average may change by e at the boundary.  This lemma
uses the long increment U only at its upper endpoint. -/
theorem separate_shared {ι : Type} [Fintype ι] [Nonempty ι]
    {P S U F D Pfar : ι → ℝ} {e : ℝ} (he : 0 ≤ e)
    (translate : avg P ≤ avg Pfar + e)
    (fit : ∀ i, Pfar i + S i ≤ U i + e)
    (shared : ∀ i, F i ≤ S i + e)
    (own : ∀ i, D i ≤ P i + e) :
    avg (fun i => |P i-D i|) ≤ avg U - avg F - avg D + 5*e := by
  have h := avg_mono (fun i => show Pfar i + F i ≤ U i + 2*e from by
    linarith only [fit i,shared i])
  rw [avg_add,avg_add,avg_const] at h
  have g := avg_mono (fun i => show |P i-D i| ≤ P i-D i+2*e from by
    apply abs_le.mpr
    constructor <;> linarith [own i])
  rw [avg_add,avg_sub,avg_const] at g
  linarith only [h,g,translate]

theorem translate_test {ι : Type} [Fintype ι] [Nonempty ι]
    {D D' P P' : ι → ℝ} {e : ℝ} (he : 0 ≤ e) (translate : avg D ≤ avg D' + e)
    (inside : ∀ i, P' i ≤ P i + e) :
    avg (fun i => |D i-D' i|) ≤ 3*e + 2 * (avg (fun i => |P i-D i|) +
      avg (fun i => |P' i-D' i|)) := by
  have ht (i : ι) : |D i-D' i| ≤ D i-D' i + 2 * (e + (|P i-D i|+|P' i-D' i|)) := by
    apply abs_le.mpr
    constructor
    · linarith only [inside i, le_abs_self (P i-D i), neg_le_abs (P' i-D' i)]
    linarith only [abs_nonneg (P i-D i), abs_nonneg (P' i-D' i), he]
  have h := avg_mono ht
  rw [avg_add,avg_sub,avg_scale,avg_add,avg_const,avg_add] at h
  linarith only [h,translate]

end BoxRank
