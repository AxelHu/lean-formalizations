import AffineFrame

/-! Measurability of the individual prices without measurable eigenvectors.
The operator sublevel set is an intersection over fixed forms and tuples. -/
noncomputable section
open FlagRecovery.Barrier.Passage Module Set
namespace Critical.Selected
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem pull_closed (r : ℕ) (c : ℝ) :
    IsClosed {D : E →L[ℝ] E | ‖pull r D‖ ≤ c} := by
  by_cases hc : 0 ≤ c
  · have eq : {D : E →L[ℝ] E | ‖pull r D‖ ≤ c} =
        ⋂ ω : Form E r, ⋂ v : Fin r → E, {D : E →L[ℝ] E | ‖ω (D ∘ v)‖ ≤ c * ‖ω‖ * ∏ i, ‖v i‖} := by
      ext D
      simp only [mem_setOf_eq,mem_iInter]
      constructor
      · intro h ω v
        apply ((pull r D ω).le_opNorm v).trans
        exact mul_le_mul_of_nonneg_right (((pull r D).le_opNorm ω).trans
          (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (by positivity)
      · intro h
        exact (pull r D).opNorm_le_bound hc fun ω =>
          (pull r D ω).opNorm_le_bound (by positivity) (h ω)
    rw [eq]
    apply isClosed_iInter
    intro ω
    apply isClosed_iInter
    intro v
    have co : Continuous (fun D : E →L[ℝ] E => D ∘ v) :=
      continuous_pi fun i => continuous_id.clm_apply continuous_const
    exact isClosed_le ((map_continuous ω).comp co).norm continuous_const
  · have eq : {D : E →L[ℝ] E | ‖pull r D‖ ≤ c} = ∅ :=
      eq_empty_of_forall_notMem (fun D h => hc ((norm_nonneg (pull r D)).trans h))
    rw [eq]
    exact isClosed_empty

variable [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

omit [FiniteDimensional ℝ E] in
theorem measurable_pull_norm (r : ℕ) :
    Measurable (fun D : E →L[ℝ] E => ‖pull r D‖) :=
  measurable_of_Iic fun c => (pull_closed r c).measurableSet

theorem measurable_axes {X : Type*} [MeasurableSpace X] {D : X → E →L[ℝ] E}
    (md : Measurable D) (inj : ∀ x, Function.Injective (D x))
    {d : ℕ} (rank : finrank ℝ E = d) :
    Measurable (fun x => affineSides (d := d) (D x)) := by
  apply measurable_pi_lambda
  intro i
  have lt : i.val < finrank ℝ E := rank.symm ▸ i.isLt
  have a := (measurable_pull_norm i.val).comp md
  have b := (measurable_pull_norm (i.val+1)).comp md
  have eq : (fun x => affineSides (D x) i) =
      fun x => -Real.log (‖pull (i.val+1) (D x)‖ / ‖pull i.val (D x)‖) := by
    funext x
    rw [euclidean_volume (inj x) lt,euclidean_volume (inj x) lt.le]
    have pos := (D x).toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp
      (inj x)
    have nz : 0 < singularProduct i.val (D x) :=
      Finset.prod_pos fun j hj => pos j ((Finset.mem_range.mp hj).trans lt)
    unfold singularProduct at nz
    unfold affineSides singularProduct
    rw [Finset.prod_range_succ,mul_div_cancel_left₀ _ nz.ne']
  rw [eq]
  exact (b.div a).log.neg

end Critical.Selected
