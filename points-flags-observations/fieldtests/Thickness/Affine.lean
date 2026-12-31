import Infinity.Applications
import Thickness.Haar
import Mathlib.Analysis.Matrix.Normed

/-! # The affine action, its stretch and its determinant -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Thickness

section AffineStep

open Matrix
open scoped Matrix.Norms.Operator
open LocalTest.Masked.Atlas LocalTest.Masked.Infinity
variable {d : ℕ} {G : Type*} [Group G] [MulAction G (Space d)]
    {D : G → Square (Fin d)} {g : G → Basis (Fin (d+1))}

/-- Translation terms are read at zero, so the linear parts are
fixed by the action and there is no projective sign choice. -/
def Acts (D : G → Square (Fin d)) : Prop :=
  ∀ (P : G) (x : Space d), P • x = P • (0 : Space d) + D P *ᵥ x

theorem of_homogeneous (ha : ∀ P x, (g P).val *ᵥ point x = point (P • x)) :
    Acts (fun P => linear (g P).val) :=
  fun P => affine_action (ha P)

theorem Acts.one (h : Acts D) : D 1 = 1 := by
  apply Matrix.mulVec_injective
  funext x
  simpa only [one_smul,zero_add,one_mulVec] using (h 1 x).symm

theorem Acts.mul (h : Acts D) (P Q : G) : D (P*Q) = D P * D Q := by
  apply Matrix.mulVec_injective
  funext x
  have he := h (P*Q) x
  rw [SemigroupAction.mul_smul,SemigroupAction.mul_smul,h P _,h P (Q • (0 : Space d)),h Q x,mulVec_add,mulVec_mulVec,
    ← add_assoc] at he
  exact (add_left_cancel he).symm

theorem Acts.nonzero (h : Acts D) (P : G) : (D P).det ≠ 0 := by
  have e : (D P).det * (D P⁻¹).det = 1 := by
    rw [← det_mul,← h.mul,mul_inv_cancel,h.one,det_one]
  exact left_ne_zero_of_mul_eq_one e

def loss (D : G → Square (Fin d)) (P : G) : ℝ := -log |(D P).det|

def stretch (D : G → Square (Fin d)) (P : G) : ℝ := log (max 1 ‖D P‖)

theorem Acts.loss_add (h : Acts D) (P Q : G) :
    loss D (P*Q) = loss D P + loss D Q := by
  rw [loss,loss,loss,h.mul,det_mul,abs_mul,
    log_mul (abs_ne_zero.mpr (h.nonzero _)) (abs_ne_zero.mpr (h.nonzero _)),neg_add]

omit [Group G] [MulAction G (Space d)] in
theorem stretch_nonneg (D : G → Square (Fin d)) (P : G) : 0 ≤ stretch D P :=
  log_nonneg (le_max_left _ _)

theorem Acts.stretch_subadd (h : Acts D) (P Q : G) :
    stretch D (P*Q) ≤ stretch D P + stretch D Q := by
  have hp (R : G) : 1 ≤ max 1 ‖D R‖ := le_max_left _ _
  rw [stretch,stretch,stretch,h.mul,← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  refine max_le (one_le_mul_of_one_le_of_one_le (hp P) (hp Q)) ?_
  exact (norm_mul_le _ _).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
    (norm_nonneg _) (by positivity))

theorem Acts.wide [MeasurableConstSMul G (Space d)] (h : Acts D) (P : G)
    (μ : Measure (Space d)) {r : ℝ} (hr : 0 < r) :
    Wide μ (fun x => P • x)
      (fun _ => (d:ℝ)*(log 3 + stretch D P) + loss D P) r := by
  have hi : Function.LeftInverse (fun x : Space d => P⁻¹ • x) (fun x => P • x) :=
    fun x => inv_smul_smul P x
  have hn : LinearMap.det (D P).toLin' ≠ 0 := by
    rw [LinearMap.det_toLin']
    exact h.nonzero P
  have hh := affine_volume (μ := μ) hr (measurable_const_smul _) hi (D P).toLin'
    (fun x => h P x) hn (le_max_left 1 ‖D P‖)
    (fun z => (Matrix.linfty_opNorm_mulVec (D P) z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  rw [show Module.finrank ℝ (Space d) = d by
    exact (Module.finrank_pi ℝ (ι := Fin d)).trans (Fintype.card_fin d),LinearMap.det_toLin',
    Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity),sub_eq_add_neg] at hh
  exact hh

end AffineStep

section Entry

open Matrix
open scoped Matrix.Norms.Operator
open LocalTest.Masked.Atlas LocalTest.Masked.Infinity
variable {d : ℕ} {G : Type*} [Group G] [MulAction G (Space d)]
    {D : G → Square (Fin d)} {g : G → Basis (Fin (d+1))}

variable [MeasurableSpace G] [MeasurableSMul G (Space d)]

theorem Acts.coords (h : Acts D) : Measurable (flat ∘ D) := by
  refine measurable_pi_iff.mpr ?_
  rintro ⟨i,j⟩
  let x : Space d := Pi.single j 1
  have e : (fun P => (flat ∘ D) P (i,j)) =
      (fun P => (P • x - P • (0 : Space d)) i) := by
    funext P
    rw [h P x,add_sub_cancel_left]
    exact congrFun (Matrix.mulVec_single_one (D P) j).symm i
  rw [e]
  exact (measurable_pi_apply i).comp
    ((measurable_smul_const x).sub (measurable_smul_const (0 : Space d)))

def unpack (u : Fin d × Fin d → ℝ) : Square (Fin d) :=
  Matrix.of fun i j => u (i,j)

theorem unpack_cont (d : ℕ) : Continuous (unpack (d := d)) :=
  continuous_matrix fun i j => continuous_apply (i,j)

theorem Acts.norm_meas (h : Acts D) : Measurable (fun P => ‖D P‖) := by
  letI : ContinuousSup ℝ≥0 := ⟨continuous_max⟩
  let F := fun (i : Fin d) (u : Fin d × Fin d → ℝ) => ∑ j, ‖u (i,j)‖₊
  have hc : Continuous (Finset.univ.sup F) := by
    apply Continuous.finset_sup
    intro i _
    apply continuous_finset_sum
    intro j _
    exact (continuous_apply (i,j)).nnnorm
  have hh : Measurable (fun P => NNReal.toReal ((Finset.univ.sup F) (flat (D P)))) :=
    (NNReal.continuous_coe.comp hc).measurable.comp h.coords
  simpa only [linfty_opNorm_def,Finset.sup_apply,F,flat] using hh

theorem Acts.stretch_meas (h : Acts D) : Measurable (stretch D) :=
  (measurable_const.max h.norm_meas).log

theorem Acts.loss_meas (h : Acts D) : Measurable (loss D) :=
  (unpack_cont d).matrix_det.abs.measurable.log.neg.comp h.coords

end Entry

section RowNorm

open Matrix
open scoped Matrix.Norms.Operator
open LocalTest.Masked.Atlas LocalTest.Masked.Infinity

variable {d : ℕ}

theorem rows_bound (M : Square (Fin d)) {B : ℝ} (hp : 0 ≤ B) (h : ∀ i j, |M i j| ≤ B) :
    ‖M‖ ≤ d*B := by
  rw [Matrix.linfty_opNorm_def]
  let t : ℝ≥0 := ⟨d*B,by positivity⟩
  change Finset.univ.sup (fun i => ∑ j, ‖M i j‖₊) ≤ t
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_sum,coe_nnnorm,Real.norm_eq_abs]
  calc
    _ ≤ ∑ _ : Fin d, B := Finset.sum_le_sum fun j _ => h i j
    _ = t := by simp [t]

variable {G : Type*} [Group G] [MulAction G (Space d)]
    {D : G → Square (Fin d)}

/-- A single uniform lower probability for all directions suffices.
We do not need zero mass on every hyperplane. -/
theorem Acts.spread {μ : Measure (Space d)} [IsProbabilityMeasure μ]
    (ha : Acts D) (hs : Spans μ point) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : G, ∀ y : Space d, ∀ δ : ℝ, 0 < δ →
      μ.real {x | δ ≤ dist (P • x) y} < c → ‖D P‖ ≤ d * (δ / c) := by
  obtain ⟨c,hc,h⟩ := hs.gauge
  refine ⟨c,hc,?_⟩
  intro P y δ hδ he
  apply rows_bound _ (by positivity)
  intro i j
  let b : Space (d+1) := Fin.cons ((P • (0:Space d)) i - y i) (D P i)
  have hh : c * ‖b‖ ≤ δ := by
    apply h _ he _ _ hδ.le
    intro x hx
    have hb : b ⬝ᵥ point x = (P • x - y) i := by
      rw [ha P x,Pi.sub_apply,Pi.add_apply]
      change b ⬝ᵥ point x = _ + D P i ⬝ᵥ x - _
      simp [b,dotProduct,Fin.sum_univ_succ]
      ring
    rw [hb,← Real.norm_eq_abs]
    apply (norm_le_pi_norm _ i).trans
    rw [← dist_eq_norm_sub]
    exact (lt_of_not_ge hx).le
  have hh' : ‖b‖ ≤ δ / c := (le_div_iff₀ hc).mpr (by rwa [mul_comm])
  simpa [b] using (norm_le_pi_norm b j.succ).trans hh'

end RowNorm

end LocalTest.Masked.Thickness
end
