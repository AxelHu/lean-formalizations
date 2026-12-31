import Recognition.Density
import Thickness.Point

/-! # A common envelope for the two volume bounds -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Classical BigOperators Topology ENNReal NNReal ProbabilityTheory
namespace Recognition
open LocalTest.Masked LocalTest.Masked.Directions LocalTest.Masked.FirstCut
open Paired Pullback Alignment Tempo Band
universe u

section Match

open Matrix
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E ≃L[ℝ] Block d} [MulAction G (Block d)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z n : Ω → E} {m : Paired.Action p μ z n}
    {l : ℕ} {F : Paired.Field E} {Δ X Y B D r a : ℝ} {P R : G}
    {v : (ℕ → A) → Block d}
variable {g : G → Atlas.Basis (Fin (d+1))}

open scoped Matrix.Norms.Operator
open LocalTest.Masked.Thickness

def matrixOf (e : Module.Basis (Fin d) ℝ E) :
    Endo E →L[ℝ] Square (Fin d) :=
  ((LinearMap.toMatrix e e).toLinearMap.comp
    LinearMap.toContinuousLinearMap.symm.toLinearMap).toContinuousLinearMap

omit [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
theorem letter_pair (h : Letter φ L m)
    (ha : ∀ P x, (g P).val *ᵥ Infinity.point x = Infinity.point (P • x)) (a : A) :
    linearPart g (L a) = matrixOf (frameBasis φ) (m.A a) ∧
    linearPart g (L a)⁻¹ = matrixOf (frameBasis φ) (m.B a) := by
  have hd : Acts (linearPart g) := of_homogeneous ha
  have ht : linearPart g (L a) = LinearMap.toMatrix (frameBasis φ) (frameBasis φ)
      (m.A a).toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply,frame_repr]
    change _ = φ (m.A a (frameBasis φ j)) i
    rw [h.linear ha,frame_at,Matrix.mulVec_single_one]
    rfl
  have hr : (m.A a).toLinearMap * (m.B a).toLinearMap = 1 := by
    ext x
    exact m.left a x
  refine ⟨ht,?_⟩
  have he : linearPart g (L a) * matrixOf (frameBasis φ) (m.B a) = 1 := by
    rw [ht]
    change _ * LinearMap.toMatrix (frameBasis φ) (frameBasis φ) (m.B a).toLinearMap = 1
    rw [← LinearMap.toMatrix_mul,hr,LinearMap.toMatrix_one]
  calc
    _ = linearPart g (L a)⁻¹ * (linearPart g (L a) * matrixOf (frameBasis φ) (m.B a)) := by
      rw [he,mul_one]
    _ = _ := by rw [← mul_assoc,← hd.mul,inv_mul_cancel,hd.one,one_mul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {ν : Measure E} [IsProbabilityMeasure ν] {s τ θ : ℝ}
     {e : Module.Basis (Fin d) ℝ E}

omit [IsProbabilityMeasure μ] in
lemma envelope (hl : Letter φ L m)
    (ha : ∀ P x, (g P).val *ᵥ Infinity.point x = Infinity.point (P • x))
    (hm : Coeff m s) (hs : 0 < s) :
    ∃ K : A → ℝ, Integrable (fun a ↦ log (K a)) p ∧
      ∀ a, 1 ≤ K a ∧ ‖linearPart g (L a)‖ < K a ∧ ‖linearPart g (L a)⁻¹‖ < K a := by
  let C := matrixOf (frameBasis φ)
  have hb (a : A) : 1 ≤ size m a := amount_big ..
  have hp (a : A) : 0 < size m a := zero_lt_one.trans_le (hb a)
  refine ⟨fun a ↦ (1+‖C‖) * size m a,?_,fun a ↦ ?_⟩
  · have hmeas : Measurable (fun a ↦ size m a) :=
      ((measurable_const.add hm.mA.norm).add hm.mB.norm).add hm.mt.norm
    have hsize : Integrable (fun a ↦ log (size m a)) p := by
      refine (hm.moment.div_const s).mono hmeas.log.aestronglyMeasurable
        (ae_of_all _ fun a ↦ ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (log_nonneg (hb a))]
      exact (log_le_rpow_div (hp a).le hs).trans (Real.le_norm_self _)
    simp_rw [log_mul (by positivity : 1+‖C‖ ≠ 0) (hp _).ne']
    exact (integrable_const _).add hsize
  rw [(letter_pair hl ha a).1,(letter_pair hl ha a).2]
  have hg (T : Endo E) (hT : ‖T‖ ≤ size m a) : ‖C T‖ < (1+‖C‖) * size m a :=
    ((C.le_opNorm T).trans (mul_le_mul_of_nonneg_left hT (norm_nonneg _))).trans_lt
      (mul_lt_mul_of_pos_right (lt_add_of_pos_left _ zero_lt_one) (hp a))
  exact ⟨one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg C)) (hb a),
    hg _ (m.controls a).1,hg _ (m.controls a).2⟩

end Match

section InverseCost

open Matrix
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {G : Type*} [Group G] {d : ℕ} [MulAction G (Block d)]
    {D₀ : G → Square (Fin d)}
open scoped Matrix.Norms.Operator
open LocalTest.Masked.Thickness

lemma opposite (h : Acts D₀) (P : G) :
    Thickness.loss D₀ P = -Thickness.loss D₀ P⁻¹ := by
  apply eq_neg_of_add_eq_zero_left
  rw [← h.loss_add,mul_inv_cancel,Thickness.loss,h.one,Matrix.det_one,abs_one,log_one,neg_zero]

theorem backward_of_action (h : Acts D₀) (P : G) :
    Backward d P (Thickness.loss D₀ P) (Thickness.stretch D₀ P⁻¹) := by
  refine ⟨(D₀ P⁻¹).toLin',P⁻¹ • (0 : Block d),fun y ↦ ?_,?_,fun y ↦ ?_,?_⟩
  · rw [h P⁻¹ y,add_comm]
    rfl
  · rw [LinearMap.det_toLin']
    exact h.nonzero _
  · have hP : 0 < max 1 ‖D₀ P⁻¹‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [Thickness.stretch,exp_log hP]
    exact (Matrix.linfty_opNorm_mulVec (D₀ P⁻¹) y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg y))
  rw [opposite h P,Thickness.loss,neg_neg,LinearMap.det_toLin']

lemma det_of_norm [NeZero d] {Y : Square (Fin d)} {t : ℝ} (h : ‖Y‖ < t) : |Y.det| < t^d := by
  have ht := lt_of_le_of_lt (norm_nonneg _) h
  have hsmall : ‖t⁻¹ • Y‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_lt_iff₀ ht,mul_one]
    exact h
  have hc : Continuous (fun X : Square (Fin d) ↦ X.det) := continuous_id.matrix_det
  have hp := (hc.tendsto _).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsmall)
  simp only [Function.comp_def,det_zero,det_pow] at hp
  have hlt := tendsto_pow_atTop_nhds_zero_iff.mp hp
  rw [det_smul,Fintype.card_fin,inv_pow,abs_mul,abs_of_pos (by positivity : 0 < (t^d)⁻¹),
    inv_mul_lt_iff₀ (by positivity),mul_one] at hlt
  exact hlt

end InverseCost

section CostFinite

open Matrix
open scoped Matrix.Norms.Operator
open LocalTest.Masked.Atlas LocalTest.Masked.Thickness
variable {A G : Type*} [MeasurableSpace A] {p : Measure A}
    [Group G] {L : A → G} {d : ℕ} [MulAction G (Block d)]
    {D₀ : G → Square (Fin d)} {K : A → ℝ}

lemma upper_log [NeZero d] {t : ℝ} (h : Acts D₀) (P : G) (ht : ‖D₀ P‖ < t) :
    -Thickness.loss D₀ P ≤ d * log t := by
  have hp : 0 < t := (norm_nonneg _).trans_lt ht
  rw [Thickness.loss,neg_neg,← log_pow]
  exact log_le_log (abs_pos.mpr (h.nonzero _)) (det_of_norm ht).le

variable [MeasurableSpace G] [MeasurableSMul₂ G (Block d)]

lemma stretch_finite (h : Acts D₀)
    (hL : Measurable L) (hi : Integrable (fun a ↦ log (K a)) p)
    (hb : ∀ a, 1 ≤ K a ∧ ‖D₀ (L a)‖ < K a) :
    Integrable (Thickness.stretch D₀ ∘ L) p := by
  apply hi.mono ((h.stretch_meas.comp hL).aestronglyMeasurable)
  refine ae_of_all _ fun a ↦ ?_
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (Thickness.stretch_nonneg _ _)]
  apply le_trans _ (Real.le_norm_self _)
  apply log_le_log (zero_lt_one.trans_le (le_max_left _ _))
  exact max_le (hb a).1 (hb a).2.le

lemma costs_finite [NeZero d] [MeasurableInv G] (h : Acts D₀)
    (hL : Measurable L) (hi : Integrable (fun a ↦ log (K a)) p)
    (hb : ∀ a, 1 ≤ K a ∧ ‖D₀ (L a)‖ < K a ∧ ‖D₀ (L a)⁻¹‖ < K a) :
    Integrable (Thickness.stretch D₀ ∘ L) p ∧
    Integrable (fun a ↦ Thickness.stretch D₀ (L a)⁻¹) p ∧
    Integrable (Thickness.loss D₀ ∘ L) p := by
  refine ⟨stretch_finite h hL hi (fun a ↦ ⟨(hb a).1,(hb a).2.1⟩),
    stretch_finite h hL.inv hi (fun a ↦ ⟨(hb a).1,(hb a).2.2⟩),?_⟩
  refine (hi.const_mul (d : ℝ)).mono (h.loss_meas.comp hL).aestronglyMeasurable
    (ae_of_all _ fun a ↦ ?_)
  rw [Function.comp_apply,Real.norm_eq_abs]
  apply le_trans _ (Real.le_norm_self _)
  apply abs_le.mpr
  constructor
  · exact neg_le.mp (upper_log h (L a) (hb a).2.1)
  rw [opposite h (L a)]
  exact upper_log h _ (hb a).2.2

end CostFinite

end Recognition
end
