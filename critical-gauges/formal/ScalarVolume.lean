import SpectralJoint
import SpectralRigidity

/-! Scaling all singular values, including repeated ones, via ratios of
exterior norms. No comparison of eigenbases is required. -/
noncomputable section
open MeasureTheory Filter Topology Module
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
open Critical.Selected.Spectral Critical.Shuffle
namespace Critical.Returns
variable {d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E}

private theorem real_scale {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : ℝ) (T : X →L[ℝ] X) : ‖s • T‖ = |s| * ‖T‖ := by
  rw [norm_smul,Real.norm_eq_abs]

omit [FiniteDimensional ℝ E] in
theorem scale_pull (r : ℕ) (s : ℝ) (A : E →L[ℝ] E) :
    pull r (s • A) = s^r • pull r A := by
  ext ω x
  change ω (fun i => s • A (x i)) = s^r • ω (A ∘ x)
  rw [ω.map_smul_univ]
  simp [Function.comp_def]

omit [FiniteDimensional ℝ E] in
theorem scalar_injective (inj : Function.Injective A) {s : ℝ} (nz : s ≠ 0) :
    Function.Injective (s • A) := by
  intro x y eq
  exact inj (smul_right_injective E nz eq)

theorem scale_logs (rank : finrank ℝ E = d) (inj : Function.Injective A)
    {s : ℝ} (ps : 0 < s) (i : Fin d) :
    logs d (s • A) i = logs d A i + Real.log s := by
  have e (k : ℕ) (le : k ≤ d) :
      row (logs d (s • A)) k = k * Real.log s + row (logs d A) k := by
    have v := positive_volume inj (le.trans rank.ge)
    rw [log_volume rank (scalar_injective inj ps.ne') le,log_volume rank inj le,scale_pull,
      real_scale,abs_of_pos (pow_pos ps k),Real.log_mul
        (pow_ne_zero _ ps.ne') v.ne',Real.log_pow]
  rw [← row_succ (logs d (s • A)) i,← row_succ (logs d A) i,e _ i.isLt,e _ (le_of_lt i.isLt)]
  push_cast
  ring

theorem logs_sum (rank : finrank ℝ E = d) (inj : Function.Injective A) :
    (∑ i, logs d A i) = Real.log |A.det| := by
  rw [← row_last,log_volume rank inj le_rfl,determinant_volume rank]

theorem upper_logs (rank : finrank ℝ E = d) (inj : Function.Injective A) (i : Fin d) :
    logs d A i ≤ height A := by
  haveI : Nontrivial E := (finrank_pos_iff (R := ℝ)).mp
    (rank.symm ▸ Nat.zero_lt_of_lt i.isLt)
  have eq : A.toLinearMap.singularValues 0 = ‖A‖ := by
    simpa only [singularProduct,Finset.prod_range_one] using one_volume A
  apply Real.log_le_log (A.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp
    inj i (rank.symm ▸ i.isLt))
  rw [← eq]
  exact A.toLinearMap.singularValues_antitone (Nat.zero_le _)

theorem lower_by_sum (v : Fin d → ℝ) {a : ℝ} (up : ∀ i, v i ≤ a) (i : Fin d) :
    a - v i ≤ d * a - ∑ j, v j := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => a - v j) (fun j _ => sub_nonneg.mpr (up j)) (Finset.mem_univ i)
  simpa [Finset.sum_sub_distrib] using h

end Critical.Returns
