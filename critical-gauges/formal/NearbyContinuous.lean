import NearbyRate

/-! Joint continuity in the affine data and the probability. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

theorem system_cont (i : Bool) : Continuous (fun z : Params => system z i) := by
  cases i
  · apply continuous_clm_apply.mpr
    intro x
    apply continuous_pi
    intro j
    simp only [system,diagonal_apply]
    fun_prop
  exact continuous_fst.comp continuous_snd

theorem shift_cont (i : Bool) : Continuous (fun z : Params => shift z i) := by
  cases i
  · exact continuous_const
  exact continuous_snd.comp continuous_snd

theorem lin_cont (w : Path) : Continuous (fun z : Params => lin z w) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih => exact (system_cont i).clm_comp ih

theorem act_cont (w : Path) (x : Point) : Continuous (fun z : Params => act z w x) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih => exact ((system_cont i).clm_apply ih).add (shift_cont i)

theorem span_cont (w : Path) : Continuous (fun z : Params => spanX z w) :=
  (continuous_apply 0).comp ((lin_cont w).clm_apply continuous_const)

def domain := {x : Params × ℝ | Small x.1 ∧ Range x.2}

theorem avg_cont (n : ℕ) (w : Path) :
    ContinuousOn (fun x => avg x.2 (ell x.1) n w) domain := by
  induction n generalizing w with
  | zero =>
    exact ((span_cont w).comp continuous_fst).continuousOn.log
      fun _ hx => (hx.1.span_pos _).ne'
  | succ n ih =>
    exact ((continuousOn_const.sub continuous_snd.continuousOn).mul (ih (w++[false]))).add
      (continuous_snd.continuousOn.mul (ih (w++[true])))

theorem finite_limit :
    TendstoUniformlyOn (fun n : ℕ => fun x => expected x.1 x.2 n / n)
      (fun x => exponent x.1 x.2) atTop domain := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  have t : Tendsto (fun n : ℕ => log 3 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,t.eventually (gt_mem_nhds he)] with n hn b
  intro x hx
  have a := (hx.1.rate hx.2).2 n
  have pn : (0:ℝ) < n := by positivity
  have low : expected x.1 x.2 n / n ≤ exponent x.1 x.2 :=
    (div_le_iff₀ pn).mpr (a.1.trans_eq (mul_comm _ _))
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr low)]
  refine lt_of_le_of_lt ?_ b
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ pn]
  linarith only [a.2]

theorem exponent_cont : ContinuousOn (fun x => exponent x.1 x.2) domain :=
  finite_limit.continuousOn (Eventually.frequently (Eventually.of_forall
    fun n => (avg_cont n []).div_const _))

theorem Small.parameter_cont (h : Small z) : ContinuousOn (exponent z) bracket := by
  exact exponent_cont.comp (f := fun p => (z,p)) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hp => ⟨h,in_range hp⟩)

end Critical.Cantor.Near
end
