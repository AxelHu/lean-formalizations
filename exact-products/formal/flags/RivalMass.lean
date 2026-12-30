import LevelKernel

/-!
A competing prediction can send at most N different input cells to
each fixed neighbourhood. Charge the mass of the actual input cells
when the competitor predicts a much more probable label. The
competitors need not be independent or even identically distributed.
-/

noncomputable section
namespace FlagRecovery.Roster
open MeasureTheory Set Function
open scoped ENNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Countable I] (μ : Measure Ω)
  [IsProbabilityMeasure μ] (cell : Ω → I)

def mass (i : I) := μ {x | cell x = i}

theorem total (mc : ∀ i, MeasurableSet {x | cell x = i}) :
    ∑' i, mass μ cell i = 1 := by
  have dis : Pairwise (Disjoint on (fun i => {x | cell x = i})) := by
    intro i j ne
    exact disjoint_left.mpr fun _ hi hj => ne (hi.symm.trans hj)
  unfold mass
  have all : (⋃ i, {x | cell x = i}) = Set.univ := by
    ext x
    simp
  rw [← measure_iUnion dis mc,all,measure_univ]

variable (R : ℝ≥0∞) (N : ℕ) (cover : I → Finset I)

def risk (i : I) : Set Ω :=
  {x | cell x ∈ cover i ∧ mass μ cell (cell x) ≤ R * mass μ cell i}

omit [Countable I] [IsProbabilityMeasure μ] in
theorem one_cell (size : ∀ i, (cover i).card ≤ N) (i : I) :
    μ (risk μ cell R cover i) ≤ N * (R * mass μ cell i) := by
  classical
  let S := (cover i).filter fun j => mass μ cell j ≤ R * mass μ cell i
  have sub : risk μ cell R cover i ⊆ ⋃ j ∈ S, {x | cell x = j} := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨cell x,Finset.mem_filter.mpr hx,rfl⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have le : S.card ≤ N := (Finset.card_filter_le _ _).trans (size i)
  calc
    _ ≤ ∑ _ ∈ S, R * mass μ cell i :=
      Finset.sum_le_sum fun _ hj => (Finset.mem_filter.mp hj).2
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast le) _

theorem one (mc : ∀ i, MeasurableSet {x | cell x = i})
    (size : ∀ i, (cover i).card ≤ N) :
    μ (⋃ i, risk μ cell R cover i) ≤ N * R := by
  refine (measure_iUnion_le _).trans ?_
  refine (ENNReal.tsum_le_tsum (one_cell μ cell R N cover size)).trans ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,total μ cell mc,mul_one]

variable {P : Type*} [Fintype P]

theorem competitors (mc : ∀ i, MeasurableSet {x | cell x = i})
    (lists : P → I → Finset I) (size : ∀ p i, (lists p i).card ≤ N)
    (bad : Set Ω)
    (witness : ∀ x ∈ bad, ∃ p i, cell x ∈ lists p i ∧
      mass μ cell (cell x) ≤ R * mass μ cell i) :
    μ bad ≤ Fintype.card P * (N * R) := by
  have inc : bad ⊆ ⋃ p, ⋃ i, risk μ cell R (lists p) i :=
    fun x hx => mem_iUnion₂.mpr (witness x hx)
  refine (measure_mono inc).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun p _ => one μ cell R N _ mc (size p))).trans ?_
  simp [nsmul_eq_mul]

end FlagRecovery.Roster
