import Frequency

/-! One-dimensional slices of the two-coordinate energy.
No restrictions on the other phase are made beyond measurability. -/

noncomputable section
namespace FlagRecovery.Energy
open Set MeasureTheory Real Filter Function

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]

/-- Unit interval bound in mesh units. -/
def IntervalMass (μ : Measure S) (X : S → ℝ) (b : ℝ) :=
  ∀ a : ℝ, μ.real {x | X x ∈ Icc a (a+1)} ≤ b

def shell (Z : S → ℝ) (j : ℕ) := {x | |Z x| ∈ Ico (j:ℝ) (j+1)}

theorem shell_average {Z : S → ℝ} (meas : Measurable Z)
    {b : ℝ} (bp : 0 ≤ b) (small : IntervalMass μ Z b)
    (prob : μ.real univ ≤ 1) :
    (∫ x, taper (Z x) ∂μ) ≤ 48 * b := by
  have ms (j : ℕ) : MeasurableSet (shell Z j) :=
    measurableSet_Ico.preimage (continuous_abs.measurable.comp meas)
  have mass (j : ℕ) : μ.real (shell Z j) ≤ b + b := by
    have inc : shell Z j ⊆
        {x | Z x ∈ Icc (j:ℝ) (j+1)} ∪ {x | Z x ∈ Icc (-(j:ℝ)-1) (-j-1+1)} := by
      intro x h
      rcases le_total 0 (Z x) with pos | neg
      · left
        change (j:ℝ) ≤ |Z x| ∧ |Z x| < j+1 at h
        rw [abs_of_nonneg pos] at h
        exact ⟨h.1,h.2.le⟩
      · right
        change (j:ℝ) ≤ |Z x| ∧ |Z x| < j+1 at h
        rw [abs_of_nonpos neg] at h
        exact ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩
    exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
      (add_le_add (small _) (small _)))
  let term (j : ℕ) := (shell Z j).indicator (fun _ => charge j)
  have ti (j : ℕ) : Integrable (term j) μ := (integrable_const _).indicator (ms j)
  have pos (j : ℕ) (x : S) : 0 ≤ term j x := indicator_nonneg (fun _ _ => charge_nn j) _
  have est (j : ℕ) : (∫ x, term j x ∂μ) ≤ (b+b) * charge j := by
    unfold term
    rw [integral_indicator_const _ (ms j), smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (mass j) (charge_nn _)
  by_contra! h
  let ε := (∫ x, taper (Z x) ∂μ) - 48*b
  have ep : 0 < ε := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt (24/ε)
  have cn : charge n < ε := by
    rw [charge_eq, div_lt_iff₀ (by positivity)]
    have a := (div_lt_iff₀ ep).mp hn
    nlinarith only [a, ep, mul_nonneg ep.le (sq_nonneg ((n:ℝ)+1))]
  have i : Integrable (fun _ : S => charge n) μ := integrable_const _
  have j := integrable_finset_sum (Finset.range n) (fun k _ => ti k)
  have bound : (∫ x, taper (Z x) ∂μ) ≤
      ∫ x, (∑ k ∈ Finset.range n, term k x) + charge n ∂μ := by
    refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => taper_nonneg _)) (j.add i) ?_
    filter_upwards with x
    change taper (Z x) ≤ (∑ k ∈ Finset.range n, term k x) + charge n
    by_cases far : (n:ℝ) ≤ |Z x|
    · exact (charge_bound far).trans (le_add_of_nonneg_left
        (Finset.sum_nonneg (fun k _ => pos k x)))
    let k := ⌊|Z x|⌋₊
    have hk : (k:ℝ) ≤ |Z x| := Nat.floor_le (abs_nonneg _)
    have mem : k ∈ Finset.range n :=
      Finset.mem_range.mpr (Nat.cast_lt.mp (lt_of_le_of_lt hk (not_le.mp far)))
    have single := Finset.single_le_sum (f := fun j => term j x) (fun j _ => pos j x) mem
    have hx : x ∈ shell Z k := ⟨hk,Nat.lt_floor_add_one _⟩
    have e : term k x = charge k := indicator_of_mem hx _
    change term k x ≤ _ at single
    rw [e] at single
    exact (charge_bound hk).trans (single.trans (le_add_of_nonneg_right (charge_nn _)))
  rw [integral_add j i, integral_const, smul_eq_mul,
      integral_finset_sum _ (fun k _ => ti k)] at bound
  have bsum := Finset.sum_le_sum (s := Finset.range n) (fun k _ => est k)
  rw [← Finset.mul_sum] at bsum
  have last := bsum.trans (mul_le_mul_of_nonneg_left (total_charge n) (add_nonneg bp bp))
  have tail := (mul_le_of_le_one_left (charge_nn n) prob).trans_lt cn
  unfold ε at tail
  linarith


theorem slice {X Y : S → ℝ} (hx : Measurable X) (hy : Measurable Y)
    {b : ℝ} (bp : 0 ≤ b) (small : IntervalMass μ X b)
    (prob : μ.real univ ≤ 1) :
    (∫ u, square μ (fun x => freq u * X x + Y x) ∂samples) ≤ 48*b := by
  let φ := fun u x => freq u * X x + Y x
  have meas : Measurable (uncurry φ) :=
    ((freq_meas.comp measurable_fst).mul (hx.comp measurable_snd)).add (hy.comp measurable_snd)
  have eq (y x) : kernel samples φ y x = taper (X y - X x) * cos (Y y - Y x) := by
    rw [← shifted]
    apply integral_congr_ae
    filter_upwards with u
    unfold φ
    congr 1
    ring
  have inner (y) : (∫ x, kernel samples φ y x ∂μ) ≤ 48*b := by
    let Z := fun x => X y - X x
    have mz : Measurable Z := measurable_const.sub hx
    have smallz : IntervalMass μ Z b := by
      intro a
      refine (measureReal_mono ?_).trans (small (X y - a - 1))
      intro z hz
      change a ≤ X y - X z ∧ X y - X z ≤ a + 1 at hz
      exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have im : Integrable (fun x => taper (Z x)) μ := by
      refine Integrable.of_bound (taper_meas.comp mz).aestronglyMeasurable 1 ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (taper_nonneg _)]
      exact taper_le_one _
    have cm := int_cosine (μ := μ) (f := fun x => Y y - Y x) (measurable_const.sub hy)
    have j : Integrable (fun x => kernel samples φ y x) μ := by
      simp_rw [eq]
      refine im.mul_bdd cm.aestronglyMeasurable (c := 1) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact abs_cos_le_one _
    refine (integral_mono j im ?_).trans (shell_average mz bp smallz prob)
    intro x
    change kernel samples φ y x ≤ taper (Z x)
    rw [eq]
    exact mul_le_of_le_one_right (taper_nonneg _) (cos_le_one _)
  have ik : Integrable (uncurry (kernel samples φ)) (μ.prod μ) :=
    (int_cos meas).integral_prod_right
  have h := integral_mono ik.integral_prod_left (integrable_const _) inner
  rw [integral_const, smul_eq_mul] at h
  rw [expand meas]
  exact h.trans (mul_le_of_le_one_left (by positivity) prob)

end FlagRecovery.Energy
