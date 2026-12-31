import Directions.Selection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Positive trigonometric sums at high frequencies -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Radial
open LocalTest.Masked.Directions

section Pulse

open Finset
variable {K : ℕ} {h x r : ℝ} {i j : Fin K}

/-- Adjacent samples of the trigonometric sum are spaced by h. -/
def freq (h : ℝ) (i j : Fin K) := ((i.val:ℝ)-j.val) * h

def pulse (K : ℕ) (h x : ℝ) :=
  ∑ i : Fin K, ∑ j : Fin K, cos (freq h i j * x)

theorem gap (hh : 0 < h) (hij : i ≠ j) : h ≤ |freq h i j| := by
  rw [freq,abs_mul,abs_of_pos hh]
  apply le_mul_of_one_le_left hh.le
  have ne : i.val ≠ j.val := (Fin.ne_iff_vne _ _).mp hij
  rcases lt_or_gt_of_ne ne with hlt|hlt
  · have hn : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hlt
    linarith only [hn,neg_le_abs ((i.val:ℝ)-j.val)]
  have hn : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast hlt
  linarith only [hn,le_abs_self ((i.val:ℝ)-j.val)]

theorem cap (hh : 0 < h) (i j : Fin K) : |freq h i j| ≤ K * h := by
  rw [freq,abs_mul,abs_of_pos hh]
  apply mul_le_mul_of_nonneg_right _ hh.le
  have hi : (i.val:ℝ) < K := Nat.cast_lt.mpr i.isLt
  have hj : (j.val:ℝ) < K := Nat.cast_lt.mpr j.isLt
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val,Nat.cast_nonneg (α := ℝ) j.val]

theorem pulse_square (K : ℕ) (h x : ℝ) :
    pulse K h x = (∑ i : Fin K, cos (i.val * h * x))^2 +
      (∑ i : Fin K, sin (i.val * h * x))^2 := by
  unfold pulse
  simp only [freq,sub_mul,cos_sub,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,sq]

theorem pulse_nonneg (K : ℕ) (h x : ℝ) : 0 ≤ pulse K h x := by
  rw [pulse_square]
  positivity

theorem pulse_high (hh : 0 < h) (hr : K * h * r ≤ 1) (hx : |x| ≤ r) :
    (K:ℝ)^2 / 2 ≤ pulse K h x := by
  have he (i j : Fin K) : (1:ℝ)/2 ≤ cos (freq h i j * x) := by
    have hb : |freq h i j * x| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (cap hh i j) hx (abs_nonneg _) (by positivity)).trans hr
    refine le_trans ?_ (one_sub_sq_div_two_le_cos (x := freq h i j * x))
    have hw := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hw
    linarith only [hw]
  apply le_trans _ (Finset.sum_le_sum (s := univ) fun i _ ↦
    Finset.sum_le_sum (s := univ) fun j _ ↦ he i j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Pulse

section Modes

open Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a w : Ω → ℝ} {q h H r : ℝ} {K : ℕ}

/-- Weighted modes of the log radius. The angular weight can be
correlated with the radius. No conditional probability is taken. -/
structure Modes (μ : Measure Ω) (a w : Ω → ℝ) (h H q : ℝ) : Prop where
  angle : Measurable w
  radius : Measurable a
  weight : Integrable w μ
  nonneg : ∀ x, 0 ≤ w x
  floor : 0 ≤ q
  decay : ∀ t : ℝ, h ≤ |t| → |t| ≤ H →
    |∫ x, w x * cos (t * a x) ∂μ| + |∫ x, w x * sin (t * a x) ∂μ| ≤ q

lemma integrable_cos (hw : Integrable w μ) (ha : Measurable a) :
    Integrable (fun x ↦ w x * cos (a x)) μ := by
  apply hw.mono (hw.aestronglyMeasurable.mul ha.cos.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

lemma integrable_sin (hw : Integrable w μ) (ha : Measurable a) :
    Integrable (fun x ↦ w x * sin (a x)) μ := by
  apply hw.mono (hw.aestronglyMeasurable.mul ha.sin.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (sin _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)

theorem Modes.shifted (P : Modes μ a w h H q) {t : ℝ} (hl : h ≤ |t|) (hu : |t| ≤ H)
    (z : ℝ) : (∫ x, w x * cos (t * (a x - z)) ∂μ) ≤ q := by
  have hm := P.radius.const_mul t
  have hc := integrable_cos P.weight hm
  have hs := integrable_sin P.weight hm
  simp_rw [mul_sub,cos_sub,mul_add,← mul_assoc]
  rw [integral_add (hc.mul_const _) (hs.mul_const _),integral_mul_const,integral_mul_const]
  apply le_trans _ (P.decay _ hl hu)
  apply add_le_add
  · apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

end Modes

section Average

open Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a w : Ω → ℝ} {q h H r : ℝ} {K : ℕ}

lemma Modes.integrable (P : Modes μ a w h H q) (z : ℝ) (K : ℕ) :
    Integrable (fun x ↦ w x * pulse K h (a x - z)) μ := by
  simp only [pulse,Finset.mul_sum]
  exact integrable_finset_sum _ fun i _ ↦ integrable_finset_sum _ fun j _ ↦
    integrable_cos P.weight ((P.radius.sub_const z).const_mul _)

theorem Modes.average (P : Modes μ a w h H q) (hh : 0 < h)
    (hc : K * h ≤ H) (z : ℝ) :
    (∫ x, w x * pulse K h (a x - z) ∂μ) ≤ K * (∫ x, w x ∂μ) + (K:ℝ)^2 * q := by
  let f := fun (i j : Fin K) (x : Ω) ↦ w x * cos (freq h i j * (a x - z))
  have hi (i j : Fin K) : Integrable (f i j) μ :=
    integrable_cos P.weight ((P.radius.sub_const z).const_mul _)
  have hb (i j : Fin K) :
      (∫ x, f i j x ∂μ) ≤ (if j = i then ∫ x, w x ∂μ else 0) + q := by
    by_cases he : j = i
    · subst j
      simpa [f,freq] using P.floor
    rw [if_neg he,zero_add]
    exact P.shifted (gap hh (Ne.symm he)) ((cap hh i j).trans hc) z
  simp only [pulse,Finset.mul_sum]
  change (∫ x, ∑ i, ∑ j, f i j x ∂μ) ≤ _
  rw [integral_finset_sum univ fun i _ ↦ integrable_finset_sum univ fun j _ ↦ hi i j]
  simp_rw [integral_finset_sum univ fun j _ ↦ hi _ j]
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hb i j).trans ?_
  simp [Finset.sum_add_distrib]
  exact le_of_eq (by ring)

variable [IsFiniteMeasure μ]

/-- One interval, in the unconditioned experiment. -/
theorem Modes.window (P : Modes μ a w h H q) (hh : 0 < h) (hk : 0 < K)
    (hc : K * h ≤ H) (hr : K * h * r ≤ 1) (z : ℝ) :
    μ.real {x | 1 ≤ w x ∧ |a x - z| ≤ r} ≤ 2 * ((∫ x, w x ∂μ) / K + q) := by
  let D := {x | 1 ≤ w x ∧ |a x - z| ≤ r}
  have hm : MeasurableSet D := (measurableSet_le measurable_const P.angle).inter
    (measurableSet_le (continuous_abs.measurable.comp (P.radius.sub_const z)) measurable_const)
  have hb : (∫ x, D.indicator (fun _ ↦ (K:ℝ)^2 / 2) x ∂μ) ≤
      K * (∫ x, w x ∂μ) + (K:ℝ)^2 * q := by
    apply le_trans _ (P.average hh hc z)
    apply integral_mono ((integrable_const _).indicator hm) (P.integrable z K)
    intro x
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      exact (pulse_high hh hr hx.2).trans
        (le_mul_of_one_le_left (pulse_nonneg _ _ _) hx.1)
    rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (P.nonneg x) (pulse_nonneg _ _ _)
  rw [integral_indicator_const _ hm,smul_eq_mul] at hb
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  refine (mul_le_mul_iff_left₀ (show 0 < (K:ℝ)^2 / 2 by positivity)).mp ?_
  exact hb.trans (le_of_eq (by field_simp))

end Average

end LocalTest.Masked.Radial
end
