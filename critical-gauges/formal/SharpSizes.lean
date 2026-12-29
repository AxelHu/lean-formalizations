import SharpGeneral

/-!
## The literal second-moment hypothesis

For tuple-valued GL letters, take precisely the maximum of the binary log
of the two matrix norms. Its square is the maximum of their squared costs.
Only the fixed unit conversion is needed to obtain the common natural-log
envelope used inside the proof.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp

variable {I J X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def logSize (A : (X →L[ℝ] X)ˣ) :=
  Real.logb 2 (max ‖A.val‖ ‖(A⁻¹).val‖)

theorem unit_inj (A : (X →L[ℝ] X)ˣ) : Function.Injective A.val := by
  intro v w e
  have f : ((A⁻¹).val * A.val) v = ((A⁻¹).val * A.val) w :=
    congrArg (A⁻¹).val e
  simpa using f

variable [Nontrivial X]

theorem logSize_dominates (A : (X →L[ℝ] X)ˣ) :
    height A.val ≤ Real.log 2 * logSize A ∧ height (A⁻¹).val ≤ Real.log 2 * logSize A := by
  rw [logSize,Real.logb,mul_div_cancel₀ _ ln_two.ne']
  exact ⟨Real.log_le_log (norm_pos_iff.mpr (inj_nonzero (unit_inj A))) (le_max_left _ _),
    Real.log_le_log (norm_pos_iff.mpr (inj_nonzero (unit_inj A⁻¹))) (le_max_right _ _)⟩

theorem logSize_nonneg (A : (X →L[ℝ] X)ˣ) : 0 ≤ logSize A := by
  obtain ⟨u,v⟩ := logSize_dominates A
  have z := comp_log (unit_inj A⁻¹) (unit_inj A)
  have e : height ((A⁻¹).val * A.val) = 0 := by simp [height]
  rw [e] at z
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ Real.log 2 * logSize A) ln_two

theorem logSize_continuous : Continuous (logSize (X := X)) := by
  have c : Continuous (fun A : (X →L[ℝ] X)ˣ => max ‖A.val‖ ‖(A⁻¹).val‖) :=
    Units.continuous_val.norm.max Units.continuous_coe_inv.norm
  exact (c.log (fun A => ((norm_pos_iff.mpr (inj_nonzero (unit_inj A))).trans_le
    (le_max_left _ _)).ne')).div_const _

variable {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  [Fintype J] [Nonempty J] [∀ j, Nontrivial (V j)]

def sizes (A : ∀ j, I → (V j →L[ℝ] V j)ˣ) (i : I) :=
  univ.sup' univ_nonempty (fun j => logSize (A j i))

def maxSquare (A : ∀ j, I → (V j →L[ℝ] V j)ˣ) (i : I) :=
  univ.sup' univ_nonempty (fun j => logSize (A j i) ^ 2)

def operators (A : ∀ j, I → (V j →L[ℝ] V j)ˣ) (j : J) (i : I) := (A j i).val

theorem sizes_sq (A : ∀ j, I → (V j →L[ℝ] V j)ˣ) (i : I) : sizes A i ^ 2 = maxSquare A i := by
  obtain ⟨j,hj,e⟩ := exists_mem_eq_sup' univ_nonempty (fun j => logSize (A j i))
  unfold sizes maxSquare
  rw [e]
  apply le_antisymm (le_sup' (fun k => logSize (A k i) ^ 2) hj)
  apply sup'_le
  intro k hk
  have le := le_sup' (fun k => logSize (A k i)) hk
  rw [e] at le
  exact pow_le_pow_left₀ (logSize_nonneg _) le _

variable [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
  {p : Measure I} {A : ∀ j, I → (V j →L[ℝ] V j)ˣ}

theorem second_of_maxSquare (hp : ∀ j, Continuous (A j)) (sq : Integrable (maxSquare A) p) :
    Second p (operators A) (fun i => Real.log 2 * sizes A i) := by
  have cont : Continuous (sizes A) := by
    apply Continuous.finset_sup'_apply
    exact fun j _ => logSize_continuous.comp (hp j)
  have le (j : J) (i : I) : Real.log 2 * logSize (A j i) ≤ Real.log 2 * sizes A i :=
    mul_le_mul_of_nonneg_left (le_sup' (fun j => logSize (A j i)) (mem_univ j)) ln_two.le
  refine ⟨measurable_const.mul cont.measurable,?_,?_,fun j i => unit_inj (A j i),
    fun j i => (logSize_dominates (A j i)).1.trans (le j i),?_⟩
  · simp_rw [mul_pow,sizes_sq]
    exact sq.const_mul _
  · intro i
    obtain ⟨j⟩ := ‹Nonempty J›
    exact (mul_nonneg ln_two.le (logSize_nonneg _)).trans (le j i)
  · exact fun j i => ⟨((A j i)⁻¹).val,unit_inj _,(A j i).inv_val,
      (logSize_dominates (A j i)).2.trans (le j i)⟩

end FlagRecovery.Barrier.Passage.Sharp
end
