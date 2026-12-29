import SimultaneousRates
import ComplexPowers

/-!
## Spectral certificates for several simultaneous costs

Take a single word. On its repetitions each normalized log norm converges to
the log of the complex spectral radius. Strict inequalities for finitely many
branches therefore hold for all sufficiently large common repetition counts.
-/

noncomputable section
open Filter Topology MeasureTheory Finset
open scoped Matrix.Norms.Operator

namespace FlagRecovery.Barrier.Passage

section Comparison

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (b : Module.Basis ι ℝ V) {T : V →L[ℝ] V}

omit [Nonempty ι] in
theorem complexMatrix_unit (inj : Function.Injective T) :
    IsUnit (complexMatrix b T) := by
  have h := (LinearMap.isUnit_iff_ker_eq_bot T.toLinearMap).mpr
    (LinearMap.ker_eq_bot.mpr inj)
  exact (h.map (LinearMap.toMatrixAlgEquiv b)).map Complex.ofRealHom.mapMatrix

/-- Log of the modulus of a maximal eigenvalue of the complexification.
The theorems use this only for injective operators. -/
def logRadius (T : V →L[ℝ] V) : ℝ :=
  Real.log (spectralRadius ℂ (complexMatrix b T)).toReal

theorem log_gelfand_complex {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] [Nontrivial R] {x : R} (unit : IsUnit x) :
    Tendsto (fun n : ℕ => Real.log ‖x ^ n‖ / n)
      atTop (𝓝 (Real.log (spectralRadius ℂ x).toReal)) := by
  obtain ⟨z, hz, eq⟩ := spectrum.exists_nnnorm_eq_spectralRadius x
  have nz : z ≠ 0 := by
    rintro rfl
    exact (spectrum.zero_notMem_iff ℂ).mpr unit hz
  have pos : 0 < (spectralRadius ℂ x).toReal := by
    rw [← eq, ENNReal.coe_toReal]
    exact norm_pos_iff.mpr nz
  have fin : spectralRadius ℂ x ≠ ⊤ := by rw [← eq]; exact ENNReal.coe_ne_top
  have root := (ENNReal.tendsto_toReal fin).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius x)
  refine (root.log pos.ne').congr ?_
  intro n
  simp only [Function.comp_apply, ENNReal.toReal_ofReal
    (Real.rpow_nonneg (norm_nonneg _) _), Real.log_rpow (norm_pos_iff.mpr (unit.pow n).ne_zero)]
  ring

omit [Nonempty ι] in
theorem complex_norm_comparison :
    ∃ D : ℝ, 0 < D ∧ ∀ S : V →L[ℝ] V,
      ‖complexMatrix b S‖ ≤ D * ‖S‖ ∧ ‖S‖ ≤ D * ‖complexMatrix b S‖ := by
  let F : (V →L[ℝ] V) →ₗ[ℝ] Matrix ι ι ℂ :=
    (Algebra.ofId ℝ ℂ).mapMatrix.toLinearMap.comp
      ((LinearMap.toMatrixAlgEquiv b).toLinearMap.comp
        LinearMap.toContinuousLinearMap.symm.toLinearMap)
  have hf : Function.Injective F := (complexMatrix_embedding b).injective
  obtain ⟨K, hK, anti⟩ := F.injective_iff_antilipschitz.mp hf
  let G := F.toContinuousLinearMap
  refine ⟨max ‖G‖ (K:ℝ), lt_max_of_lt_right (by exact_mod_cast hK), fun S => ?_⟩
  constructor
  · exact (G.le_opNorm S).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (anti.le_mul_norm (map_zero F) S).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

variable [Nontrivial V]

omit [FiniteDimensional ℝ V] in
theorem power_norm_pos (inj : Function.Injective T) (n : ℕ) : 0 < ‖T ^ n‖ := by
  apply norm_pos_iff.mpr
  apply inj_nonzero
  induction n with
  | zero => rw [pow_zero]; exact Function.injective_id
  | succ n ih => rw [pow_succ]; exact ih.comp inj

theorem log_gelfand_real (inj : Function.Injective T) :
    Tendsto (fun n : ℕ => Real.log ‖T ^ n‖ / n) atTop (𝓝 (logRadius b T)) := by
  have u := complexMatrix_unit b inj
  have lim := log_gelfand_complex u
  obtain ⟨D, hD, cmp⟩ := complex_norm_comparison b
  have err := tendsto_const_div_atTop_nhds_zero_nat (Real.log D)
  have up := err.add lim
  have low := lim.sub err
  rw [zero_add] at up
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low up
  · intro n
    have p : 0 < ‖complexMatrix b (T ^ n)‖ := by
      rw [complexMatrix_pow]
      exact norm_pos_iff.mpr (u.pow n).ne_zero
    have h := Real.log_le_log p (cmp (T ^ n)).1
    rw [Real.log_mul hD.ne' (power_norm_pos inj n).ne', complexMatrix_pow] at h
    dsimp only
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · intro n
    have p : 0 < ‖complexMatrix b (T ^ n)‖ := by
      rw [complexMatrix_pow]
      exact norm_pos_iff.mpr (u.pow n).ne_zero
    have h := Real.log_le_log (power_norm_pos inj n) (cmp (T ^ n)).2
    rw [Real.log_mul hD.ne' p.ne', complexMatrix_pow] at h
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem logRadius_le_log_norm (inj : Function.Injective T) :
    logRadius b T ≤ Real.log ‖T‖ := by
  apply le_of_tendsto (log_gelfand_real b inj)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n), mul_comm, ← Real.log_pow]
  exact Real.log_le_log (power_norm_pos inj n) (norm_pow_le _ _)

end Comparison

section Joint

variable {I J K : Type*} [Fintype J] [Finite K]
  {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  [∀ j, FiniteDimensional ℝ (V j)] [∀ j, Nontrivial (V j)]
  {ι : J → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
  (b : ∀ j, Module.Basis (ι j) ℝ (V j)) (T : ∀ j, I → V j →L[ℝ] V j)
  (a : K → J → ℝ)

/-- For a fixed word the limit is simultaneous in all branches.
This direction does not require nonnegative coefficients. -/
theorem joint_spectral_eventually (inj : ∀ j i, Function.Injective (T j i))
    (w : List I) (r : K → ℝ)
    (strict : ∀ k, ∑ j, a k j * logRadius (b j) (prodOp (T j) w) < r k) :
    ∀ᶠ n : ℕ in atTop, ∀ k,
      ∑ j, a k j * logOp (T j) (List.replicate n w).flatten < n * r k := by
  apply eventually_all.mpr
  intro k
  have lim := tendsto_finset_sum univ (fun j _ =>
    (log_gelfand_real (b j) (prod_inj (inj j) w)).const_mul (a k j))
  filter_upwards [lim.eventually_lt_const (strict k), eventually_gt_atTop (0:ℕ)] with n h hn
  rw [mul_comm (n:ℝ) (r k), ← div_lt_iff₀ (by positivity : (0:ℝ) < n), Finset.sum_div]
  simpa only [logOp, height, prod_copies, mul_div_assoc] using h

/-- A single common power works, even if the optimal powers of the separate
matrices are different. This equivalence is deterministic. -/
theorem joint_spectral_words (inj : ∀ j i, Function.Injective (T j i))
    (pos : ∀ k j, 0 ≤ a k j) :
    (∃ w, ∀ k, ∑ j, a k j * logOp (T j) w < 0) ↔
      ∃ w, ∀ k, ∑ j, a k j * logRadius (b j) (prodOp (T j) w) < 0 := by
  constructor
  · rintro ⟨w, h⟩
    refine ⟨w, fun k => lt_of_le_of_lt (sum_le_sum fun j _ => ?_) (h k)⟩
    exact mul_le_mul_of_nonneg_left
      (logRadius_le_log_norm (b j) (prod_inj (inj j) w)) (pos k j)
  · rintro ⟨w, h⟩
    obtain ⟨n, hn⟩ := (joint_spectral_eventually b T a inj w (fun _ => 0) h).exists
    exact ⟨(List.replicate n w).flatten, by simpa only [mul_zero] using hn⟩

end Joint

section Excursions

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [Nonempty K]
  {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  [∀ j, FiniteDimensional ℝ (V j)] [∀ j, Nontrivial (V j)]
  {ι : J → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
  (b : ∀ j, Module.Basis (ι j) ℝ (V j)) (T : ∀ j, I → V j →L[ℝ] V j)
  (a : K → J → ℝ) [MeasurableSpace I] [MeasurableSingletonClass I]
  (q : Measure I) [IsProbabilityMeasure q] (hq : ∀ i, 0 < q.real {i})

/-- Spectral version of the finite simultaneous criterion. -/
theorem joint_spectral_excursions (inj : ∀ j i, Function.Injective (T j i))
    (pos : ∀ k j, 0 ≤ a k j) (lo : jointRate T a (law q hq) ≤ 0) :
    Excursions q (jointCost T a) ↔
      ∃ w, w ≠ [] ∧ ∀ k, ∑ j, a k j * logRadius (b j) (prodOp (T j) w) < 0 := by
  rw [joint_excursions T a q hq inj pos lo, joint_spectral_words b T a inj pos]
  refine ⟨?_, fun ⟨w, _, h⟩ => ⟨w, h⟩⟩
  rintro ⟨w, h⟩
  refine ⟨w, ?_, h⟩
  rintro rfl
  have e (j : J) : logRadius (b j) (prodOp (T j) []) = 0 := by
    have lim := log_gelfand_real (b j) (prod_inj (inj j) [])
    simp only [prodOp, one_pow, norm_one, Real.log_one, zero_div] at lim
    exact tendsto_nhds_unique lim tendsto_const_nhds
  obtain ⟨k⟩ := ‹Nonempty K›
  simpa [e] using h k

end Excursions

end FlagRecovery.Barrier.Passage
end
