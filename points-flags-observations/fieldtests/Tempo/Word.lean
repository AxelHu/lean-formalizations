import Alignment.Endpoint

/-! # The last coordinate and expected stretch -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Tempo
open Paired Pullback Alignment
universe u

section Last

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}

def unlast (W : Type u) [MeasurableSpace W] (k : ℕ) :
    (Fin (k+1) → W) ≃ᵐ (Fin k → W) × W :=
  (MeasurableEquiv.piFinSuccAbove (fun _ ↦ W) (Fin.last k)).trans MeasurableEquiv.prodComm

lemma unlast_law (p : Measure W) [IsProbabilityMeasure p] (k : ℕ) :
    MeasurePreserving (unlast W k) (words p (k+1)) ((words p k).prod p) :=
  Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove (fun _ ↦ p)
    (Fin.last k))

lemma word_inverse (m : Paired.Action p μ z n) (k : ℕ) (w : Fin (k+1) → W) :
    (word m (k+1)).B w =
      ((word m k).B (fun i ↦ w i.succ)).comp (m.B (w 0)) := by
  change ((word m k).B (fun i ↦ w (Fin.succAbove 0 i))).comp (m.B (w 0)) = _
  simp only [Fin.zero_succAbove]

lemma last_inverse (m : Paired.Action p μ z n) (k : ℕ) (w : Fin (k+1) → W) :
    (word m (k+1)).B w =
      (m.B (w (Fin.last k))).comp ((word m k).B (fun i ↦ w i.castSucc)) := by
  induction k with
  | zero =>
    rw [word_inverse]
    rfl
  | succ k ih =>
    rw [word_inverse,ih,word_inverse]
    simp only [Fin.castSucc_succ,Fin.castSucc_zero,Fin.succ_last,ContinuousLinearMap.comp_assoc]

lemma last_dual (m : Paired.Action p μ z n) (k : ℕ) (w : Fin (k+1) → W) :
    (word m (k+1)).dual w =
      ((word m k).join m).dual (unlast W k w) := by
  unfold Paired.Action.dual
  rw [last_inverse]
  change ContinuousLinearMap.adjoint _ = ContinuousLinearMap.adjoint
    ((m.B (w (Fin.last k))).comp ((word m k).B (fun i ↦ w ((Fin.last k).succAbove i))))
  rw [Fin.succAbove_last]

end Last

section Lengths

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}

def stretch (m : Paired.Action p μ z n) (x : E) (w : W) :=
  Real.log ‖m.dual w x‖

def mean (m : Paired.Action p μ z n) (x : E) := ∫ w, stretch m x w ∂p

def after (m : Paired.Action p μ z n) (w : W) (x : E) := axis (m.dual w x)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] in
lemma after_unit (m : Paired.Action p μ z n) (hx : ‖x‖ = 1) (w : W) :
    ‖after m w x‖ = 1 := axis_unit (norm_pos_iff.mp (m.dual_log w hx).1)

lemma stretch_join (m : Paired.Action p μ z n) (l : Paired.Action q μ z n) (hx : ‖x‖ = 1)
    (w : W) (v : V) :
    stretch (m.join l) x (w,v) = stretch l x v + stretch m (after l v x) w := by
  letI := FiniteDimensional.complete ℝ E
  have he : (m.join l).dual (w,v) x = ‖l.dual v x‖ • m.dual w (after l v x) := by
    rw [after,← map_smul,scale_axis,Paired.Action.dual]
    change ContinuousLinearMap.adjoint ((l.B v).comp (m.B w)) x = _
    rw [ContinuousLinearMap.adjoint_comp]
    rfl
  unfold stretch
  rw [he,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
    Real.log_mul (l.dual_log v hx).1.ne' (m.dual_log w (after_unit l hx v)).1.ne']

variable [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] in
lemma meas_stretch (hm : Measurable m.B) (x : E) : Measurable (stretch m x) := by
  have hc : Continuous fun T : Endo E ↦ ‖T x‖ := by fun_prop
  exact (hc.measurable.comp (dual_meas hm)).log

variable [MeasurableSpace E]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] in
lemma int_stretch (hm : Coeff m s) (hs : 0 < s) (hx : ‖x‖ = 1) :
    Integrable (stretch m x) p := by
  refine (hm.moment.div_const s).mono (meas_stretch hm.mB x).aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  have he : 0 ≤ size m w := zero_le_one.trans (amount_big ..)
  exact (Real.norm_eq_abs _).trans_le (((m.dual_log w hx).2.trans
    (Real.log_le_rpow_div he hs)).trans (Real.le_norm_self _))

end Lengths

end Tempo
end
