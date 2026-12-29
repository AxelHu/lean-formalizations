import SpectralFit

/-! Partial sums of the ordered log singular values and the inverse
operation of consecutive differences. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [Nonempty A] [StandardBorelSpace A] [Countable A]
    {p : Measure (M × A)} [IsProbabilityMeasure p]
    {d : ℕ} {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {π : W → Paths M A} {shift : W ≃ᵐ W} {past : Past W}

variable {a : ℕ → Paths M A → Fin d → ℝ} {l : Fin d → ℝ}
    {D : M × A → ℝ} {h : ℝ}

def entry (z : Fin d → ℝ) (i : ℕ) := if hi : i < d then z ⟨i,hi⟩ else 0

def row (z : Fin d → ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, entry z i

theorem row_zero (z : Fin d → ℝ) : row z 0 = 0 := by simp [row]

theorem row_succ (z : Fin d → ℝ) (i : Fin d) :
    row z (i.val+1) - row z i.val = z i := by
  simp [row,entry,Finset.sum_range_succ,i.isLt]

theorem row_last (z : Fin d → ℝ) : row z d = ∑ i, z i := by
  rw [row,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp [entry,i.isLt]

theorem row_rate {x : ℕ → Fin d → ℝ}
    (e : ∀ i, Tendsto (fun n => x n i / n) atTop (𝓝 (l i))) (k : ℕ) :
    Tendsto (fun n => row (x n) k / n) atTop (𝓝 (row l k)) := by
  simp only [row,Finset.sum_div]
  apply tendsto_finset_sum
  intro i _
  by_cases hi : i < d
  · simpa [entry,hi] using e ⟨i,hi⟩
  simp [entry,hi]

def differences (f : ℕ → Lp ℝ 2 ν) (d : ℕ) :
    (Fin d → ℝ) →ₗ[ℝ] Lp ℝ 2 ν where
  toFun z := ∑ i, z i • (f (i.val+1) - f i.val)
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum,mul_smul]

omit [IsProbabilityMeasure ν] in
theorem difference_unit (f : ℕ → Lp ℝ 2 ν) (i : Fin d) :
    differences f d (axis i) = f (i.val+1) - f i.val := by
  simp [axis,differences,Pi.single_apply]

omit [IsProbabilityMeasure ν] in
theorem difference_trace (f : ℕ → Lp ℝ 2 ν) :
    differences f d 1 = f d - f 0 := by
  change (∑ i : Fin d, (1:ℝ) • (f (i.val+1) - f i.val)) = _
  simp only [one_smul]
  rw [Fin.sum_univ_eq_sum_range (fun n => f (n+1) - f n) d,Finset.sum_range_sub]

theorem tick_sum {ι : Type*} (f : ι → Lp ℝ 2 ν) (s : Finset ι)
    (e : ∀ i, Tick past shift (f i)) : Tick past shift (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tick_zero past shift ν
  | @insert i s mem ih =>
    rw [Finset.sum_insert mem]
    exact (e i).add ih

theorem tick_rows {f : ℕ → Lp ℝ 2 ν} (e : ∀ k ≤ d, Tick past shift (f k))
    (z : Fin d → ℝ) : Tick past shift (differences f d z) := by
  apply tick_sum
  intro i
  refine Tick.smul ?_ (z i)
  have j : Tick past shift (-f i.val) := by simpa using (e _ i.isLt.le).smul (-1)
  rw [sub_eq_add_neg]
  exact (e _ i.isLt).add j

omit [IsProbabilityMeasure ν] in
theorem bound_rows (keep : MeasurePreserving shift ν ν)
    {x : W → ℕ → Fin d → ℝ} {f : ℕ → Lp ℝ 2 ν}
    (e : ∀ k ≤ d, Bounded shift (fun w n => row (x w n) k) (row l k) (f k))
    (i : Fin d) :
    Bounded shift (fun w n => x w n i) (l i) (differences f d (axis i)) := by
  rw [difference_unit]
  have u := (e (i.val+1) i.isLt).sub (e i.val i.isLt.le) keep
  simp only [row_succ] at u
  exact u

end Critical.Selected.Spectral
end
