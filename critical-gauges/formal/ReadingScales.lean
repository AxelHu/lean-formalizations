import ReadingMass
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Analysis.SpecificLimits.Basic

/-! Integer logarithmic scales, a summable exceptional-set lemma,
and the upper local dimension estimate on the line. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ENNReal NNReal
namespace Critical.Fine

def zoom (n : ℕ) := exp (-(n:ℝ))
def decay (s : ℝ) (n : ℕ) := exp (-s*n)

theorem zoom_pos (n : ℕ) : 0 < zoom n := exp_pos _
theorem decay_pos (s : ℝ) (n : ℕ) : 0 < decay s n := exp_pos _
theorem zoom_one (n : ℕ) : zoom n ≤ 1 := exp_le_one_iff.mpr (by simp)

theorem zoom_add (n m : ℕ) : zoom (n+m) = zoom n * zoom m := by
  rw [zoom,zoom,zoom,Nat.cast_add,neg_add,exp_add]

theorem zoom_mono : Antitone zoom := by
  intro m n h
  exact exp_le_exp.mpr (neg_le_neg (by exact_mod_cast h))

theorem zoom_limit : Tendsto zoom atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem decay_limit {s : ℝ} (hs : 0 < s) : Tendsto (decay s) atTop (𝓝 0) := by
  simp_rw [show decay s = (fun n => exp (-s) ^ n) from funext fun n => by
    rw [decay,mul_comm,exp_nat_mul]]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hs))

theorem ae_exponential {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : ℕ → Set X} {C s : ℝ} (hs : 0 < s)
    (bound : ∀ᶠ n in atTop, μ.real (S n) ≤ C * decay s n) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ S n := by
  have h := (summable_geometric_of_lt_one (exp_pos (-s)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hs))).mul_left C
  have sum : Summable (fun n => μ.real (S n)) := by
    refine Summable.of_norm_bounded_eventually_nat h ?_
    filter_upwards [bound] with n hn
    rw [Real.norm_of_nonneg measureReal_nonneg]
    rwa [decay,mul_comm (-s),exp_nat_mul] at hn
  have eq : (∑' n, μ (S n)) = ENNReal.ofReal (∑' n, μ.real (S n)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) sum]
    exact tsum_congr fun n => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  exact ae_eventually_notMem (eq.trans_ne ENNReal.ofReal_ne_top)

theorem shrink_event {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : ℕ → Set X} (ms : ∀ n, MeasurableSet (S n))
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ S n) :
    Tendsto (fun n => μ.real (S n)) atTop (𝓝 0) := by
  have a : Tendsto (fun n => μ (S n)) atTop (𝓝 (μ ∅)) :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty ms
      (h.mono fun _ hx => hx.mono fun _ hn => iff_of_false hn (notMem_empty _))
  rw [measure_empty] at a
  simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp a

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The event that infinitely many of these small balls are unusually heavy. -/
def bad (μ : Measure ℝ) (s : ℝ) :=
  {y | ¬ ∀ᶠ n in atTop, mass μ y (zoom n) ≤ decay s n}

theorem bad_m (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) : MeasurableSet (bad μ s) := by
  have eq : bad μ s = (⋃ k : ℕ, ⋂ n ≥ k, {y | mass μ y (zoom n) ≤ decay s n})ᶜ := by
    ext y
    simp only [bad,mem_compl_iff,mem_setOf_eq,mem_iUnion,mem_iInter,eventually_atTop]
  rw [eq]
  exact (MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => measurableSet_le (mass_measurable μ _) measurable_const).compl

/-- A uniform upper local dimension bound on each bounded interval.
The counting measure in the second variable is ordinary length. -/
theorem upper_on_ball (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : 1 < t)
    (k : ℕ) : ∀ᵐ y ∂μ, y ∈ closedBall (0:ℝ) k →
      ∀ᶠ n in atTop, decay t n ≤ mass μ y (zoom n) := by
  let S := fun n => {y | y ∈ closedBall (0:ℝ) k ∧ mass μ y (zoom n) < decay t n}
  let B := closedBall (0:ℝ) ((k:ℝ)+1)
  have bound (n : ℕ) : μ.real (S n) ≤ volume.real B * decay (t-1) n := by
    have ms : MeasurableSet (S n) := measurableSet_closedBall.inter
      (measurableSet_lt (mass_measurable _ _) measurable_const)
    have l : zoom n * μ.real (S n) ≤ decay t n * volume.real B := by
      refine count_pairs (r := zoom n / 2) ms measurableSet_closedBall
        measure_closedBall_lt_top.ne (zoom_pos n).le (decay_pos _ _).le ?_ ?_ ?_
      · intro x hx y hy
        rw [mem_closedBall] at hy ⊢
        have h := mem_closedBall.mp hx.1
        linarith only [zoom_one n,h,hy,dist_triangle y x 0]
      · intro x _
        rw [mass,Real.volume_real_closedBall (half_pos (zoom_pos n)).le]
        linarith
      · intro x h
        rw [show 2*(zoom n/2) = zoom n by ring]
        exact h.2.le
    refine (mul_le_mul_iff_right₀ (zoom_pos n)).mp (l.trans_eq ?_)
    rw [decay,decay,zoom,mul_left_comm,← exp_add]
    rw [show -(n:ℝ) + -(t-1)*n = -t*n by ring,mul_comm]
  have a := ae_exponential (S := S) (sub_pos.mpr ht) (Eventually.of_forall bound)
  exact a.mono fun _ hx hk => hx.mono fun _ h => le_of_not_gt fun l => h ⟨hk,l⟩

theorem upper (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : 1 < t) :
    ∀ᵐ y ∂μ, ∀ᶠ n in atTop, decay t n ≤ mass μ y (zoom n) := by
  filter_upwards [ae_all_iff.mpr (upper_on_ball μ ht)] with y h
  obtain ⟨k,hk⟩ := exists_nat_gt (dist y 0)
  exact h k (mem_closedBall.mpr hk.le)

end Critical.Fine
end
