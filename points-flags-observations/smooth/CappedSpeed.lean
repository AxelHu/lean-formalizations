import BlockSchedule
import WeightedSteps

noncomputable section
namespace FlagRecovery.Smooth
open Filter
open scoped Topology

namespace Schedule
open scoped Classical
variable {γ : ℝ}

def cap (γ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  max (1 / (γ + n)) (min (1 / γ) x)

theorem positive (hg : 1 ≤ γ) (n : ℕ) (x : ℝ) : 0 < cap γ n x := by
  have hp : 0 < γ := by linarith
  exact lt_of_lt_of_le (by positivity : 0 < 1 / (γ + n)) (le_max_left _ _)

theorem bounds (hg : 1 ≤ γ) (n : ℕ) (x : ℝ) :
    1 / (γ + n) ≤ cap γ n x ∧ cap γ n x ≤ 1 / γ := by
  have hp : 0 < γ := by linarith
  exact ⟨le_max_left _ _, max_le
    (one_div_le_one_div_of_le hp (le_add_of_nonneg_right (Nat.cast_nonneg _))) (min_le_left _ _)⟩

theorem converges {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / γ)
    (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun n => cap γ n (f n)) atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => γ + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => 1 / (γ + n)) atTop (𝓝 0) :=
    by simpa only [one_div] using (tendsto_inv_atTop_zero.comp ht)
  simpa only [cap,min_eq_right ha',max_eq_right ha] using
    hz.max ((tendsto_const_nhds (x := 1/γ)).min h)

def choice (f g : ℕ → ℝ) (n : ℕ) : ℝ := if first n then f n else g n

def rise (γ : ℝ) (f g : ℕ → ℝ) (n : ℕ) : ℝ := 1 / cap γ n (choice f g n)

theorem rise_bounds (hg : 1 ≤ γ) (f g : ℕ → ℝ) (n : ℕ) :
    γ ≤ rise γ f g n ∧ rise γ f g n ≤ γ + n := by
  have hp : 0 < γ := by linarith
  obtain ⟨h,h'⟩ := bounds hg n (choice f g n)
  unfold rise
  constructor
  · simpa only [one_div_one_div] using
      one_div_le_one_div_of_le (positive hg n _) h'
  · simpa only [one_div_one_div] using
      one_div_le_one_div_of_le (by positivity : 0 < 1 / (γ+n)) h

def path (hg : 1 ≤ γ) (f g : ℕ → ℝ) : Depth where
  w n := ∑ j ∈ Finset.range n, rise γ f g j
  initial := by simp
  step n := by
    rw [Finset.sum_range_succ]
    exact add_le_add (le_refl _) (hg.trans (rise_bounds hg _ _ _).1)

theorem spent (hg : 1 ≤ γ) (f g : ℕ → ℝ) (n : ℕ) :
    (path hg f g).w n ≤ n * (γ + n) := by
  unfold path
  dsimp only
  refine (Finset.sum_le_sum (g := fun _ => γ+n) (fun j hj => ?_)).trans_eq (by simp [mul_add])
  exact (rise_bounds hg f g j).2.trans
    (add_le_add (le_refl _) (Nat.cast_le.mpr (Finset.mem_range.mp hj).le))

theorem step_speed (hg : 1 ≤ γ) (f g : ℕ → ℝ) (n : ℕ) :
    (path hg f g).speed n = cap γ n (choice f g n) := by
  simp [Depth.speed, Depth.slope, path, Finset.sum_range_succ, rise]

theorem step_floor (hg : 1 ≤ γ) (f g : ℕ → ℝ) (n : ℕ) :
    γ ≤ (path hg f g).slope n := by
  simpa [Depth.slope, path, Finset.sum_range_succ] using (rise_bounds hg f g n).1
end Schedule
end FlagRecovery.Smooth
