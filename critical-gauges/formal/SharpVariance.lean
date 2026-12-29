import SharpOrthogonal

/-!
## Variances and time reversal

The variance of a martingale sum is exactly linear. Reversing the index
of a finite sum amounts to one norm-preserving shift; this does not
require any statement about reversing a strong invariance principle.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {θ : Ω ≃ᵐ Ω} {H : Past Ω} {x y : Lp ℝ 2 μ}

def burst (h : MeasurePreserving θ μ μ) (x : Lp ℝ 2 μ) (n : ℕ) :=
  ∑ i ∈ range n, moved h i x

theorem moved_inverse (h : MeasurePreserving θ μ μ) (k : MeasurePreserving θ.symm μ μ)
    {i n : ℕ} (le : i ≤ n) (x : Lp ℝ 2 μ) :
    moved h n (moved k i x) = moved h (n-i) x := by
  apply Lp.ext
  have rev : Function.LeftInverse (⇑θ.symm) (⇑θ) := θ.symm_apply_apply
  filter_upwards [moved_ae h n (moved k i x),
    (h.iterate n).quasiMeasurePreserving.ae_eq (moved_ae k i x),
    moved_ae h (n-i) x] with ω a b c
  change moved k i x (θ^[n] ω) = x ((⇑θ.symm)^[i] (θ^[n] ω)) at b
  rw [a,b,c]
  have e : θ^[n] ω = θ^[i] (θ^[n-i] ω) := by rw [← Function.iterate_add_apply,Nat.add_sub_of_le le]
  rw [e,rev.iterate i _]

theorem burst_reverse (h : MeasurePreserving θ μ μ) (k : MeasurePreserving θ.symm μ μ)
    (x : Lp ℝ 2 μ) (n : ℕ) : ‖burst h x n‖ = ‖burst k x n‖ := by
  cases n with
  | zero => simp [burst]
  | succ n =>
    have e : burst h x (n+1) = moved h n (burst k x (n+1)) := by
      rw [burst,burst,map_sum,← sum_range_reflect (fun i => moved h i x)]
      refine sum_congr rfl fun i hi => ?_
      exact (moved_inverse h k (Nat.le_of_lt_succ (mem_range.mp hi)) x).symm
    rw [e,LinearIsometry.norm_map]

variable [IsProbabilityMeasure μ]

theorem Tick.burst_sq (z : Tick H θ x) (act : PastAction μ θ H) (n : ℕ) :
    ‖burst act.ergodic.toMeasurePreserving x n‖ ^ 2 = n * ‖x‖ ^ 2 := by
  let h := act.ergodic.toMeasurePreserving
  induction n with
  | zero => simp [burst]
  | succ n ih =>
    have orth : ⟪burst h x n,moved h n x⟫ = 0 := by
      rw [burst,sum_inner]
      exact sum_eq_zero fun i hi => z.orthogonal act (mem_range.mp hi)
    have e : burst h x (n+1) = burst h x n + moved h n x := sum_range_succ _ n
    change ‖burst h x (n+1)‖ ^ 2 = _
    rw [e,norm_add_sq_real,orth,LinearIsometry.norm_map,ih,Nat.cast_succ]
    ring

theorem Tick.burst_norm (z : Tick H θ x) (act : PastAction μ θ H) (n : ℕ) :
    ‖burst act.ergodic.toMeasurePreserving x n‖ = Real.sqrt n * ‖x‖ := by
  have e := congrArg Real.sqrt (z.burst_sq act n)
  rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg x)] at e

end FlagRecovery.Barrier.Passage.Sharp
end
