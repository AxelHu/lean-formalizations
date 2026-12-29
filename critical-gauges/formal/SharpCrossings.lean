import SharpMoments

/-!
## First crossings and all subintervals

The marginal tail is measured at the initial time. We never condition its
law on a crossing. Summability is used both down the diagonal and at each
fixed start, bypassing measurability issues for an unbounded supremum.
-/

noncomputable section
open Filter Topology ProbabilityTheory MeasureTheory
open scoped ENNReal
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- First endpoint at which the loss exceeds t. -/
def first (L : ℕ → Ω → ℝ) (t : ℝ) (m : ℕ) : Set Ω :=
  {x | t < L m x ∧ ∀ k < m, L k x ≤ t}

omit mΩ in
theorem first_disjoint (L : ℕ → Ω → ℝ) (t : ℝ) :
    Pairwise (Function.onFun Disjoint (first L t)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases ne.lt_or_gt with h | h
  · exact hi.1.not_ge (hj.2 i h)
  · exact hj.1.not_ge (hi.2 j h)

omit mΩ in
theorem first_union (L : ℕ → Ω → ℝ) (t : ℝ) :
    (⋃ n, first L t n) = {x | ∃ n, t < L n x} := by
  classical
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,h.1⟩
  intro h
  change ∃ n, t < L n x at h
  exact ⟨Nat.find h, Nat.find_spec h, fun _ l => le_of_not_gt (Nat.find_min h l)⟩

/-- Summation over disjoint first crossings is lossless. -/
theorem dual_tail {L : ℕ → Ω → ℝ} {t : ℝ} {U : Set Ω}
    (meas : ∀ n, MeasurableSet (first L t n)) (mu : MeasurableSet U)
    (test : ∀ n, μ (first L t n) ≤ 2 * μ (first L t n ∩ U)) :
    μ {x | ∃ n, t < L n x} ≤ 2 * μ U := by
  rw [← first_union]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum test).trans ?_)
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (tsum_meas_le_meas_iUnion_of_disjoint μ
    (fun i => (meas i).inter mu) (fun i j h => ?_)).trans (measure_mono ?_)
  · exact (first_disjoint L t h).mono Set.inter_subset_left Set.inter_subset_left
  · exact Set.iUnion_subset fun _ => Set.inter_subset_right

variable [IsProbabilityMeasure μ]
  {L : ℕ → ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}

/-- Any deterministic schedule of starting points is allowed. -/
theorem scheduled (tail : ∀ i t, 0 ≤ t →
      μ {x | ∃ j, t < L i j x} ≤ 2 * μ {x | t < U i x})
    (same : ∀ i, IdentDistrib (U i) (U 0) μ μ)
    (mom : Integrable (fun x => (U 0 x)^2) μ)
    (a : ℕ → ℕ) {δ : ℝ} (p : 0 < δ) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j, L (a n) j x ≤ δ * Real.sqrt n := by
  letI : MeasureSpace Ω := {volume := μ}
  let X (x : Ω) := (U 0 x)^2 / δ^2
  have intg : Integrable X μ := mom.div_const _
  have base := tsum_prob_mem_Ioi_lt_top intg
    (show 0 ≤ X from fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
  let B := fun n : ℕ => {x | ∃ j, δ * Real.sqrt n < L (a n) j x}
  have cmp (n : ℕ) : μ (B n) ≤ 2 * μ {x | X x ∈ Set.Ioi (n:ℝ)} := by
    refine (tail (a n) _ (by positivity : 0 ≤ δ * Real.sqrt n)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have eq := (same (a n)).measure_mem_eq
      (measurableSet_Ioi (a := δ * Real.sqrt n))
    apply le_trans eq.le
    refine measure_mono fun x hx => ?_
    change δ * Real.sqrt n < U 0 x at hx
    change (n:ℝ) < (U 0 x)^2 / δ^2
    rw [lt_div_iff₀ (by positivity : 0 < δ ^ 2), mul_comm,
      ← Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← mul_pow]
    exact pow_lt_pow_left₀ hx (by positivity) (by decide)
  have b : (∑' n, μ (B n)) < ⊤ := by
    refine (ENNReal.tsum_le_tsum cmp).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by norm_num) base
  filter_upwards [ae_eventually_notMem b.ne] with x hx
  filter_upwards [hx] with n no
  exact fun j => le_of_not_gt fun large => no ⟨j,large⟩

/-- Uniformity over arbitrary end times after seeing the complete path. -/
theorem all_starts (tail : ∀ i t, 0 ≤ t →
      μ {x | ∃ j, t < L i j x} ≤ 2 * μ {x | t < U i x})
    (same : ∀ i, IdentDistrib (U i) (U 0) μ μ)
    (mom : Integrable (fun x => (U 0 x)^2) μ) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i ≤ n, ∀ j, L i j x ≤ ε * Real.sqrt n := by
  have one (δ : ℝ) (p : 0 < δ) : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      ∀ i ≤ n, ∀ j, L i j x ≤ δ * Real.sqrt n := by
    have fix := ae_all_iff.mpr fun i => scheduled tail same mom (fun _ => i) p
    filter_upwards [fix, scheduled tail same mom id p] with x early diag
    obtain ⟨M,hM⟩ := eventually_atTop.1 diag
    have all := (Finset.range M).finite_toSet.eventually_all.mpr fun i _ => early i
    filter_upwards [all] with n low
    intro i hi j
    rcases lt_or_ge i M with a | b
    · exact low i (Finset.mem_range.mpr a) j
    exact (hM i b j).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (Nat.cast_le.mpr hi)) p.le)
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => one (1 / ((k:ℝ)+1)) (by positivity))]
    with x hx
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  filter_upwards [hx k] with n hn
  exact fun i hi j => (hn i hi j).trans (mul_le_mul_of_nonneg_right hk.le (Real.sqrt_nonneg _))

end FlagRecovery.Barrier.Passage.Sharp
end
