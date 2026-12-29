import JetNonflat

/-! Sequential versions of the three-rate tests. The functions may
change with the index; no compactness theorem for spaces of analytic
functions is needed. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem compact_test {D : ℕ → Point →L[ℝ] F} {z : Point} {L : ℝ}
    (hz : ∀ i, z i ≠ 0) (w : Path) (cap : ∀ j, ‖D j‖ ≤ L)
    (C : ℝ) (test : ∀ n : ℕ, ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ j, ‖D j (partLin w (shrink n z))‖ ≤ C*((3/5:ℝ)^2)^n + r j) :
    Tendsto D atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  by_contra fail
  have follow (j : ℕ) : ∃ i ≥ j, ε ≤ dist (D i) 0 := by
    by_contra! h
    exact fail (eventually_atTop.mpr ⟨j,h⟩)
  choose i late large using follow
  obtain ⟨A,_,φ,inc,t⟩ := (isCompact_closedBall (0 : Point →L[ℝ] F) L).tendsto_subseq
    (x := D ∘ i) (fun j => mem_closedBall.mpr (by rw [dist_zero_right]; exact cap (i j)))
  have deep := (tendsto_atTop_mono late tendsto_id).comp inc.tendsto_atTop
  have zero : A = 0 := by
    apply decay_test hz w A C
    intro n
    obtain ⟨r,r0,b⟩ := test n
    have ev : Continuous (fun B : Point →L[ℝ] F => B (partLin w (shrink n z))) := by fun_prop
    have lo := (ev.continuousAt.tendsto.comp t).norm
    have hi := (r0.comp deep).const_add (C*((3/5:ℝ)^2)^n)
    rw [add_zero] at hi
    exact le_of_tendsto_of_tendsto' lo hi (fun j => b (i (φ j)))
  rw [zero] at t
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp t ε ep).exists
  exact not_lt.mpr (large (φ j)) hj

theorem first_limit {M L : ℝ} (pl : 0 ≤ L) (D : ℕ → Point → Point →L[ℝ] F)
    (bound : ∀ j, ∀ x ∈ Q, ‖D j x‖ ≤ M)
    (lip : ∀ j, ∀ x ∈ Q, ∀ y ∈ Q, ‖D j x - D j y‖ ≤ L * ‖x-y‖)
    (miss : ∀ w, Tendsto (fun j => D j (word w 0) (partLin w ex)) atTop (𝓝 0))
    (w : Path) : Tendsto (fun j => D j (word w 0)) atTop (𝓝 0) := by
  refine compact_test transported_ne w (fun j => bound j _ (word_Q w zero_Q))
    (L*‖headPoint‖*‖transported‖) ?_
  intro n
  have v := (miss (trial w n)).norm
  rw [norm_zero] at v
  refine ⟨_,v,?_⟩
  intro j
  have dist0 : ‖word w 0 - word (trial w n) 0‖ ≤ (3/5:ℝ)^n * ‖headPoint‖ := by
    rw [norm_sub_rev,trial_point w n]
    exact shifted w headPoint n
  have c := (lip j _ (word_Q w zero_Q) _ (word_Q (trial w n) zero_Q)).trans
    (mul_le_mul_of_nonneg_left dist0 pl)
  have d : ‖partLin w (shrink n transported)‖ ≤ (3/5:ℝ)^n * ‖transported‖ :=
    by simpa only [partLin_apply] using shifted w transported n
  have upper := ((D j (word w 0)-D j (word (trial w n) 0)).le_opNorm
    (partLin w (shrink n transported))).trans
    (mul_le_mul c d (norm_nonneg _) (by positivity))
  rw [ContinuousLinearMap.sub_apply] at upper
  rw [trial_linear]
  apply sub_le_iff_le_add.mp
  exact ((norm_sub_norm_le _ _).trans upper).trans_eq
    (by rw [← pow_mul,mul_comm 2,pow_mul]; ring)

theorem higher_limit {M L : ℝ} (pl : 0 ≤ L) (g : ℕ → Point → F)
    (diff : ∀ j, Differentiable ℝ (g j))
    (bound : ∀ j, ∀ x ∈ Q, ‖fderiv ℝ (g j) x‖ ≤ M)
    (lip : ∀ j, ∀ x ∈ Q, ∀ y ∈ Q,
      ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ L * ‖x-y‖)
    (miss : ∀ w, Tendsto (fun j => g j (word w 0)) atTop (𝓝 0))
    (w : Path) : Tendsto (fun j => fderiv ℝ (g j) (word w 0)) atTop (𝓝 0) := by
  refine compact_test head_ne w (fun j => bound j _ (word_Q w zero_Q))
    (L*‖headPoint‖*‖headPoint‖) ?_
  intro n
  have v := ((miss (trial w n)).sub (miss w)).norm
  rw [sub_zero,norm_zero] at v
  refine ⟨_,v,?_⟩
  intro j
  have b : ‖word (trial w n) 0 - word w 0‖ ≤ (3/5:ℝ)^n * ‖headPoint‖ := by
    rw [trial_point]
    exact shifted w headPoint n
  have a : ‖word w 0 - word w 0‖ ≤ (3/5:ℝ)^n * ‖headPoint‖ := by
    rw [sub_self,norm_zero]
    positivity
  have h := first_order (diff j) pl (lip j) (word_Q w zero_Q) (word_Q (trial w n) zero_Q)
    (word_Q w zero_Q) a b
  have t := h.trans (mul_le_mul_of_nonneg_left b (by positivity))
  have e : word (trial w n) 0 - word w 0 = partLin w (shrink n headPoint) := by
    rw [trial_point,partLin_apply]
  rw [e,norm_sub_rev] at t
  apply sub_le_iff_le_add.mp
  exact ((norm_sub_norm_le _ _).trans t).trans_eq
    (by rw [← pow_mul,mul_comm 2,pow_mul]; ring)

end Critical.Cantor.Jets
end
