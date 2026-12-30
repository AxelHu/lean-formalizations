import Taper
import Mathlib.Tactic.Positivity

/-! Quantitative low-frequency cost and the summation over spatial shells. -/

noncomputable section
namespace FlagRecovery.Energy
open Set MeasureTheory Real Filter

def lowBand (s : ℝ) := {u : Sample | |freq u| ≤ s}

theorem low_meas (s : ℝ) : MeasurableSet (lowBand s) :=
  measurableSet_le (continuous_abs.measurable.comp freq_meas) measurable_const

theorem low_prob {s : ℝ} (hs : 0 ≤ s) :
    samples.real (lowBand s) ≤ 2*s := by
  let f := (lowBand s).indicator (fun _ => (1:ℝ))
  have i : Integrable f samples := (integrable_const _).indicator (low_meas s)
  have b (x : ℝ) : (∫ y, f (x,y) ∂unitLaw) ≤ 2*s := by
    let I := Icc (x-s) (x+s)
    have mi : MeasurableSet I := measurableSet_Icc
    have subset : (fun y => (x,y)) ⁻¹' lowBand s = I := by
      ext y
      change |x-y| ≤ s ↔ x-s ≤ y ∧ y ≤ x+s
      rw [abs_le]
      constructor <;> intro a <;> constructor <;> linarith [a.1,a.2]
    have e : (fun y => f (x,y)) = I.indicator (fun _ => 1) := by
      rw [← subset]
      ext y
      by_cases h : (x,y) ∈ lowBand s <;> simp [f, Set.indicator, h]
    rw [e, integral_indicator_const _ mi, smul_eq_mul, mul_one,
        unitLaw, measureReal_restrict_apply mi]
    refine (measureReal_mono (inter_subset_left (s := I) (t := Ioc 0 1))
      (by unfold I; exact measure_Icc_lt_top.ne)).trans ?_
    rw [show I = Icc (x-s) (x+s) from rfl, volume_real_Icc, max_le_iff]
    constructor <;> linarith
  have a := integral_mono i.integral_prod_left (integrable_const _) b
  rw [← integral_prod f i, integral_const, probReal_univ, one_smul] at a
  unfold f at a
  rwa [integral_indicator_const _ (low_meas s), smul_eq_mul, mul_one] at a

def charge (j : ℕ) : ℝ := 24 / ((j:ℝ)+1) - 24 / ((j:ℝ)+2)

theorem charge_eq (j : ℕ) :
    charge j = 24 / (((j:ℝ)+1)*((j:ℝ)+2)) := by
  unfold charge
  field_simp
  ring

theorem charge_nn (j : ℕ) : 0 ≤ charge j := by
  rw [charge_eq]
  positivity

theorem total_charge (n : ℕ) : ∑ j ∈ Finset.range n, charge j ≤ 24 := by
  have e (n : ℕ) : ∑ j ∈ Finset.range n, charge j = 24 - 24 / ((n:ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, charge, Nat.cast_succ,
        show (n:ℝ)+1+1 = n+2 by ring]
      ring
  rw [e]
  exact sub_le_self _ (by positivity)

/-- The charge only depends on a lower bound for the distance. -/
theorem charge_bound {t : ℝ} {j : ℕ} (h : (j:ℝ) ≤ |t|) :
    taper t ≤ charge j := by
  by_cases hz : j = 0
  · rw [hz, charge_eq]
    norm_num
    linarith [taper_le_one t]
  have hp : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  rw [charge_eq, le_div_iff₀ (by positivity)]
  have a : ((j:ℝ)+1)*((j:ℝ)+2) ≤ 6 * t^2 := by
    have sqb := pow_le_pow_left₀ (Nat.cast_nonneg j) h 2
    rw [sq_abs] at sqb
    nlinarith [sq_nonneg ((j:ℝ)-1)]
  exact (mul_le_mul_of_nonneg_left a (taper_nonneg t)).trans
    (by nlinarith only [taper_decay t])

end FlagRecovery.Energy
