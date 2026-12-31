import EndpointPair

noncomputable section
namespace FlagRecovery.Smooth
open Filter
open scoped Topology

/-- No change of endpoints between successive integer sampling times.
Neither the sequence of information gains nor their ratios need converge. -/
theorem between_levels {I : ℝ → ℝ} (hI : Monotone I) {l u : ℝ}
    (h : Endpoints (fun n => I n / n) l u)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, l - ε ≤ I t / t ∧ I t / t ≤ u + ε := by
  have hp : 0 < ε/2 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h.lower _ hp).and (h.upper _ hp))
  have hl : ∀ᶠ t : ℝ in atTop, |l-ε/2| ≤ ε/2 * t :=
    (eventually_ge_atTop (|l-ε/2| / (ε/2))).mono fun _ ht => (div_le_iff₀' hp).mp ht
  have hu : ∀ᶠ t : ℝ in atTop, |u+ε/2| ≤ ε/2 * t :=
    (eventually_ge_atTop (|u+ε/2| / (ε/2))).mono fun _ ht => (div_le_iff₀' hp).mp ht
  filter_upwards [hl,hu,eventually_gt_atTop (0 : ℝ),
    tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (N+1))] with t h₁ h₂ ht hn
  let n := ⌊t⌋₊
  have h₃ : (n : ℝ) ≤ t := Nat.floor_le ht.le
  have h₄ : t ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  have hv : 0 < n := by omega
  have h₅ := (le_div_iff₀ (Nat.cast_pos.mpr hv)).mp (hN n (by omega)).1
  have h₆ := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))).mp (hN (n+1) (by omega)).2
  rw [Nat.cast_add,Nat.cast_one] at h₆
  constructor
  · rw [le_div_iff₀ ht]
    have hb := mul_le_mul (le_abs_self (l-ε/2)) (show t - n ≤ 1 by linarith)
      (sub_nonneg.mpr h₃) (abs_nonneg _)
    linarith [hI h₃]
  · rw [div_le_iff₀ ht]
    have hb := mul_le_mul (le_abs_self (u+ε/2)) (show (n : ℝ) + 1 - t ≤ 1 by linarith)
      (sub_nonneg.mpr h₄) (abs_nonneg _)
    linarith [hI h₄]
end FlagRecovery.Smooth
