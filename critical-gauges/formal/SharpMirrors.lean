import SharpVariance

/-!
## A cohomological isometry for forward and backward martingale differences

Every matched pair differs by an L² coboundary on the same two-sided
system. Finite linear combinations still have this property, and their
norms agree because the discrepancy of their partial sums is bounded.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ : Ω ≃ᵐ Ω}
    {H G : Past Ω} {h : MeasurePreserving θ μ μ}
    {x y z w : Lp ℝ 2 μ}

structure Mirrors (h : MeasurePreserving θ μ μ) (H G : Past Ω) (x y : Lp ℝ 2 μ) : Prop where
  left : Tick H θ x
  right : Tick G θ.symm y
  transfer : ∃ b : Lp ℝ 2 μ, x - y = moved h 1 b - b

theorem moved_step (h : MeasurePreserving θ μ μ) (x : Lp ℝ 2 μ) (n : ℕ) :
    moved h n (moved h 1 x) = moved h (n+1) x := by
  apply Lp.ext
  filter_upwards [moved_ae h n (moved h 1 x),
    (h.iterate n).quasiMeasurePreserving.ae_eq (moved_ae h 1 x),
    moved_ae h (n+1) x] with ω a b c
  change moved h 1 x (θ^[n] ω) = x (θ (θ^[n] ω)) at b
  rw [a,b,c,Function.iterate_succ_apply']

theorem moved_zero (h : MeasurePreserving θ μ μ) (x : Lp ℝ 2 μ) :
    moved h 0 x = x := Lp.ext (moved_ae h 0 x)

theorem Mirrors.gap (a : Mirrors h H G x y) :
    ∃ C : ℝ, ∀ n, |‖burst h x n‖ - ‖burst h y n‖| ≤ C := by
  obtain ⟨b,eq⟩ := a.transfer
  refine ⟨‖b‖+‖b‖,fun n => (abs_norm_sub_norm_le _ _).trans ?_⟩
  have sub : burst h x n - burst h y n = moved h n b - b := by
    rw [burst,burst,← sum_sub_distrib]
    simp_rw [← map_sub,eq,map_sub,moved_step]
    rw [sum_range_sub (fun i => moved h i b),moved_zero]
  rw [sub]
  exact (norm_sub_le _ _).trans (by rw [LinearIsometry.norm_map])

theorem Mirrors.smul (a : Mirrors h H G x y) (r : ℝ) : Mirrors h H G (r • x) (r • y) := by
  obtain ⟨b,e⟩ := a.transfer
  refine ⟨a.left.smul r,a.right.smul r,r • b,?_⟩
  rw [← smul_sub,e,map_smul,smul_sub]

variable [IsProbabilityMeasure μ]

theorem Mirrors.add (a : Mirrors h H G x y) (b : Mirrors h H G z w) :
    Mirrors h H G (x+z) (y+w) := by
  obtain ⟨u,p⟩ := a.transfer
  obtain ⟨v,q⟩ := b.transfer
  refine ⟨a.left.add b.left,a.right.add b.right,u+v,?_⟩
  rw [map_add,add_sub_add_comm,p,q,add_sub_add_comm]

theorem Mirrors.sum {J : Type*} {X Y : J → Lp ℝ 2 μ} (s : Finset J)
    (a : ∀ j, Mirrors h H G (X j) (Y j)) :
    Mirrors h H G (∑ j ∈ s, X j) (∑ j ∈ s, Y j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨tick_zero _ _ _,tick_zero _ _ _,0,by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (a i).add ih

theorem Mirrors.norm (a : Mirrors h H G x y) (left : PastAction μ θ H)
    (right : PastAction μ θ.symm G) : ‖x‖ = ‖y‖ := by
  obtain ⟨C,bound⟩ := a.gap
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt ((C / |‖x‖ - ‖y‖|)^2)
  have le : C / |‖x‖ - ‖y‖| < Real.sqrt n := by
    exact lt_of_le_of_lt (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hn)
  have high := (div_lt_iff₀ pos).mp le
  have low := bound n
  rw [burst_reverse h right.ergodic.toMeasurePreserving y n,
    a.right.burst_norm right n] at low
  have eq : ‖burst h x n‖ = Real.sqrt n * ‖x‖ := a.left.burst_norm left n
  rw [eq,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at low
  exact high.not_ge low

end FlagRecovery.Barrier.Passage.Sharp
end
