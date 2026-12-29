import NearbyTrials

/-! Compactness for the moving test vectors. The words are fixed
when the data vary, so only ordinary continuity of finite products
is used. No function-space compactness hypothesis is needed. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

variable {Z : ℕ → Params} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]

theorem compact_test (h : Small z) (seq : Tendsto Z atTop (𝓝 z))
    {D : ℕ → Point →L[ℝ] F} {v : Params → Point} {L : ℝ}
    (cv : Continuous v) (hv : Bright (v z)) (w : Path) (cap : ∀ j, ‖D j‖ ≤ L)
    (C : ℝ) (test : ∀ n : ℕ, ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ j, ‖D j (lin (Z j) w (down (Z j) n (v (Z j))))‖ ≤ C*((61/100:ℝ)^2)^n + r j) :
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
    apply h.vanish hv w A C
    intro n
    obtain ⟨r,r0,b⟩ := test n
    have ev : Continuous (fun x : Params => lin x w (down x n (v x))) :=
      (lin_cont w).clm_apply ((lin_cont _).clm_apply cv)
    have ev2 : Continuous (fun x : (Point →L[ℝ] F) × Point => x.1 x.2) := by fun_prop
    have lo := (ev2.continuousAt.tendsto.comp
      (t.prodMk_nhds (ev.continuousAt.tendsto.comp (seq.comp deep)))).norm
    have hi := (r0.comp deep).const_add (C*((61/100:ℝ)^2)^n)
    rw [add_zero] at hi
    exact le_of_tendsto_of_tendsto' lo hi (fun j => b (i (φ j)))
  rw [zero] at t
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp t ε ep).exists
  exact not_lt.mpr (large (φ j)) hj

theorem first_limit (h : Small z) (seq : Tendsto Z atTop (𝓝 z)) (all : ∀ j, Small (Z j))
    {M L : ℝ} (pl : 0 ≤ L) (D : ℕ → Point → Point →L[ℝ] F)
    (bound : ∀ j, ∀ x ∈ Q, ‖D j x‖ ≤ M)
    (lip : ∀ j, ∀ x ∈ Q, ∀ y ∈ Q, ‖D j x - D j y‖ ≤ L * ‖x-y‖)
    (miss : ∀ w, Tendsto (fun j => D j (act (Z j) w 0) (lin (Z j) w ex)) atTop (𝓝 0))
    (w : Path) : Tendsto (fun j => D j (act (Z j) w 0)) atTop (𝓝 0) := by
  refine compact_test h seq (v := fun x => x.2.1 ex) (by fun_prop) h.bright_column w
    (fun j => bound j _ ((all j).in_Q w zero_Q)) (L*3*3) ?_
  intro n
  have v := (miss (trial w n)).norm
  rw [norm_zero] at v
  refine ⟨_,v,?_⟩
  intro j
  have b := (all j).bias_short w n
  rw [norm_sub_rev] at b
  have c := (lip j _ ((all j).in_Q w zero_Q) _ ((all j).in_Q (trial w n) zero_Q)).trans
    (mul_le_mul_of_nonneg_left b pl)
  have upper := ((D j (act (Z j) w 0)-D j (act (Z j) (trial w n) 0)).le_opNorm
    (lin (Z j) (trial w n) ex)).trans
    (mul_le_mul c ((all j).column_short w n) (norm_nonneg _) (by positivity))
  rw [ContinuousLinearMap.sub_apply] at upper
  rw [← trial_linear]
  apply sub_le_iff_le_add.mp
  exact ((norm_sub_norm_le _ _).trans upper).trans_eq
    (by rw [← pow_mul,mul_comm 2,pow_mul]; ring)

theorem higher_limit (h : Small z) (seq : Tendsto Z atTop (𝓝 z)) (all : ∀ j, Small (Z j))
    {M L : ℝ} (pl : 0 ≤ L) (g : ℕ → Point → F)
    (diff : ∀ j, Differentiable ℝ (g j))
    (bound : ∀ j, ∀ x ∈ Q, ‖fderiv ℝ (g j) x‖ ≤ M)
    (lip : ∀ j, ∀ x ∈ Q, ∀ y ∈ Q,
      ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ L * ‖x-y‖)
    (miss : ∀ w, Tendsto (fun j => g j (act (Z j) w 0)) atTop (𝓝 0))
    (w : Path) : Tendsto (fun j => fderiv ℝ (g j) (act (Z j) w 0)) atTop (𝓝 0) := by
  refine compact_test h seq (v := fun x => x.2.2) (by fun_prop) h.bright_bias w
    (fun j => bound j _ ((all j).in_Q w zero_Q)) (L*3*3) ?_
  intro n
  have v := ((miss (trial w n)).sub (miss w)).norm
  rw [sub_zero,norm_zero] at v
  refine ⟨_,v,?_⟩
  intro j
  have b := (all j).bias_short w n
  have a : ‖act (Z j) w 0 - act (Z j) w 0‖ ≤ (61/100:ℝ)^n * 3 := by
    rw [sub_self,norm_zero]
    positivity
  have e := first_order (diff j) pl (lip j) ((all j).in_Q w zero_Q)
    ((all j).in_Q (trial w n) zero_Q) ((all j).in_Q w zero_Q) a b
  have t := e.trans (mul_le_mul_of_nonneg_left b (by positivity))
  rw [trial_point,norm_sub_rev] at t
  apply sub_le_iff_le_add.mp
  exact ((norm_sub_norm_le _ _).trans t).trans_eq
    (by rw [← pow_mul,mul_comm 2,pow_mul]; ring)

end Critical.Cantor.Near
end
