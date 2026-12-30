import CappedReports
import Mathlib.Tactic.FieldSimp

/-!
Restore the full entropy for a sequence of random reports. The
number of leaves grows at most exponentially, with no hypothesis
on occupied geometric scales. No limit on a boundary fee divided
by the truncation parameter is required.
-/

noncomputable section
namespace FlagRecovery.Cap
open MeasureTheory Filter Real
open scoped Topology

theorem sublinear {Ω L ι : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    [∀ n, Fintype (L n)] {k : ℕ → ℝ} (r : ∀ n, Report (L n) (ι n) (μ n) (k n))
    {c : ℝ} (cp : 0 ≤ c)
    (size : ∀ᶠ n in atTop, (Fintype.card (L n) : ℝ) ≤ exp (c * n))
    (kp : ∀ᶠ n in atTop, 0 < k n)
    (ks : Tendsto (fun n => k n / (n:ℝ)) atTop (𝓝 0))
    (boundary : Tendsto (fun n => (r n).B / (n:ℝ)) atTop (𝓝 0))
    (interior : Tendsto (fun n => (r n).T / k n) atTop (𝓝 0)) :
    Tendsto (fun n => (r n).H / (n:ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have b := (boundary.add ((ks.add (tendsto_const_nhds (x := c))).mul interior)).add h1
  simp only [zero_add,mul_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds b ?_ ?_
  · filter_upwards [size,kp] with n sn kn
    exact div_nonneg ((r n).average kn (by positivity) sn).2.1 (Nat.cast_nonneg _)
  filter_upwards [size,kp,eventually_gt_atTop 0] with n sn kn hn
  have np : 0 < (n:ℝ) := by positivity
  calc
    _ ≤ ((r n).B + (1+c*n/k n) * (r n).T + 1) / (n:ℝ) :=
      div_le_div_of_nonneg_right ((r n).average kn (by positivity) sn).2.2 np.le
    _ = _ := by field_simp

end FlagRecovery.Cap
