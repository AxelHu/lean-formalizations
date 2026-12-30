import ExteriorProfile
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
The height argument for translations. A place space may contain atoms
and positive-dimensional parameter boxes. The arithmetic lower bound
enters as an integral inequality for the negative part of a logarithm.
-/

noncomputable section
namespace FlagRecovery.Block
open MeasureTheory Set Filter

variable {G I V : Type*} [Group G] [MeasurableSpace V]

structure Places (G I V : Type*) [Group G] [MeasurableSpace V] where
  mass : Measure V
  finite : IsFiniteMeasure mass
  profile : V → Profile G I
  frame : ∀ v, Frames (profile v)
  degree : ℝ
  common : ∀ v, (frame v).degree = degree
  nonneg : 0 ≤ degree
  errable : Integrable (fun v => (frame v).error) mass
  expable : ∀ x z, Integrable (fun v => (profile v).expense x z) mass

namespace Places
variable (s : Places G I V)

def cost (x z : G) := ∫ v, (s.profile v).expense x z ∂s.mass

def base := ∫ v, (s.frame v).error ∂s.mass

/-- A uniform bound for the positive logarithm of any one entry.
A different singular frame may be used at each place. -/
theorem integrated {x z y t : G} (same : x*z = y*t) {a : V → ℝ}
    (ha : Integrable a s.mass)
    (entry : ∀ᵐ v ∂s.mass, a v ≤ max ((s.frame v).norm.log (x⁻¹*y)) 0) :
    (∫ v, a v ∂s.mass) ≤ (s.degree+2) * (s.base + s.cost x z + s.cost y t) := by
  have hu := (s.errable.add (s.expable x z)).add (s.expable y t)
  have mono : ∀ᵐ v ∂s.mass, a v ≤ (s.degree+2) *
      ((s.frame v).error + (s.profile v).expense x z + (s.profile v).expense y t) := by
    filter_upwards [entry] with v h
    have e := (s.frame v).read_left same
    rw [s.common] at e
    exact h.trans e
  refine (integral_mono_ae ha (hu.const_mul _) mono).trans_eq ?_
  simp only [Pi.add_apply, integral_const_mul, base, cost]
  have hpair : Integrable (fun v => (s.frame v).error + (s.profile v).expense x z) s.mass :=
    s.errable.add (s.expable x z)
  rw [integral_add hpair (s.expable y t),
      integral_add s.errable (s.expable x z)]

/-- The preferred branch has mass one. Use the signed log at
the complex branches (including the real branch on the whole box),
the positive part at the discrete places, and zero at the separately
counted physical embedding. No Diophantine lower bound at that
single physical point is assumed. -/
structure NonzeroEntry (x y : G) (k gap : ℝ) where
  primary : Set V
  measurable : MeasurableSet primary
  size : s.mass.real primary = 1
  score : V → ℝ
  integrable : Integrable score s.mass
  upper : ∀ᵐ v ∂s.mass, max (score v) 0 ≤ max ((s.frame v).norm.log (x⁻¹*y)) 0
  arithmetic : -k * (1 + ∫ v, max (score v) 0 ∂s.mass) ≤
    ∫ v, score v ∂s.mass
  shrink : ∀ᵐ v ∂s.mass, v ∈ primary → score v ≤ -gap

theorem negative_cost {x y : G} {k gap : ℝ} (e : s.NonzeroEntry x y k gap) :
    gap ≤ ∫ v, max (-e.score v) 0 ∂s.mass := by
  letI := s.finite
  have source : Integrable (e.primary.indicator (fun _ => gap)) s.mass :=
    (integrable_const gap).indicator e.measurable
  have small : (∫ v, e.primary.indicator (fun _ => gap) v ∂s.mass) = gap := by
    rw [integral_indicator e.measurable, setIntegral_const, e.size, one_smul]
  apply le_trans small.ge
  refine integral_mono_ae source e.integrable.neg_part ?_
  filter_upwards [e.shrink] with v hv
  by_cases h : v ∈ e.primary
  · rw [indicator_of_mem h]
    exact le_max_of_le_left (by linarith only [hv h])
  rw [indicator_of_notMem h]
  exact le_max_right _ _

theorem height_comparison {x y : G} {k gap : ℝ} (e : s.NonzeroEntry x y k gap) :
    gap ≤ (k+1) * (1 + ∫ v, max (e.score v) 0 ∂s.mass) := by
  have eq : (∫ v, max (e.score v) 0 ∂s.mass) - (∫ v, max (-e.score v) 0 ∂s.mass) =
      ∫ v, e.score v ∂s.mass := by
    rw [← integral_sub e.integrable.pos_part e.integrable.neg_part]
    apply integral_congr_ae
    filter_upwards with v
    rcases le_total (e.score v) 0 with neg|pos
    · rw [max_eq_right neg, max_eq_left (neg_nonneg.mpr neg)]
      linarith
    rw [max_eq_left pos, max_eq_right (neg_nonpos.mpr pos), sub_zero]
  linarith only [s.negative_cost e, eq, e.arithmetic]

/-- With deterministic upper bounds c on both candidates' integrated
losses and deviations, a longer guard excludes every nonzero coordinate. -/
theorem guard {x z y t : G} (same : x*z = y*t) {k gap c : ℝ} (kp : 0 ≤ k)
    (first : s.cost x z ≤ c) (second : s.cost y t ≤ c)
    (long : (k+1) * (1 + (s.degree+2)*(s.base+c+c)) < gap) :
    ¬ Nonempty (s.NonzeroEntry x y k gap) := by
  rintro ⟨e⟩
  have plus := e.integrable.pos_part
  have bound := s.integrated same plus e.upper
  refine long.not_ge ((s.height_comparison e).trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (bound.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl first) second)
      (by linarith only [s.nonneg])))) (by linarith only [kp])

/-- After cancellation of a common prefix the two candidate linear
parts agree. A difference in the translations would give a nonzero
entry controlled by the common continuation. -/
theorem unique {x y b z t : G} (same : x * b * z = y * b * t)
    {k gap c : ℝ} (kp : 0 ≤ k)
    (first : s.cost x (b*z) ≤ c) (second : s.cost y (b*t) ≤ c)
    (long : (k+1) * (1 + (s.degree+2)*(s.base+c+c)) < gap)
    (coordinate : x ≠ y → Nonempty (s.NonzeroEntry x y k gap)) : x = y := by
  rw [mul_assoc, mul_assoc y] at same
  exact Classical.byContradiction fun ne =>
    s.guard same kp first second long (coordinate ne)

end Places
end FlagRecovery.Block
