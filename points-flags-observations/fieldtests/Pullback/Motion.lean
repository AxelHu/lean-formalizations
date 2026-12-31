import Pullback.Budget

/-! # Exact pullback, leading displacement and the second block -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Pullback
open Paired
universe u

section Motion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} (m : Paired.Action p μ z n)
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q] (l : Paired.Action q μ z n)
    (w : W) (v : V) (F : Paired.Field E) (Δ : ℝ) (y : E)

def act (y : E) := m.A w y + m.trans w
def undo (y : E) := m.B w (y - m.trans w)
def trial (y : E) := undo m w (act m w y + Δ • atPoint F (act m w y))

def first := m.B w (atPoint F (m.trans w))
def leading := l.B v (first m w F)

omit [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
lemma act_at (x : X) : act m w (z x) = z (m.step (w,x)) := (m.point _ _).symm

omit [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
lemma exact_trial :
    trial m w F Δ y = y + Δ • m.B w (atPoint F (act m w y)) := by
  unfold trial undo
  rw [add_sub_right_comm,map_add,map_smul]
  exact congrArg (· + Δ • m.B w (atPoint F (act m w y)))
    (by rw [act,add_sub_cancel_right,inverse_right (m.left w)])

omit [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
lemma single_motion :
    dist (trial m w F Δ y) y ≤ |Δ| * ‖m.B w‖*((1+‖act m w y‖)*‖F‖) := by
  rw [exact_trial,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (((m.B w).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (atPoint_norm ..) (norm_nonneg _))) (abs_nonneg _)

lemma act_join : act (m.join l) (w,v) y = act m w (act l v y) := by
  simp only [act,Paired.Action.join,map_add,add_assoc,ContinuousLinearMap.comp_apply]

lemma leading_size :
    ‖leading m l w v F‖ ≤ ‖(m.join l).B (w,v)‖*((1+‖m.trans w‖)*‖F‖) :=
  (((m.join l).B (w,v)).le_opNorm (atPoint F (m.trans w))).trans
    (mul_le_mul_of_nonneg_left (atPoint_norm ..) (norm_nonneg _))

theorem approximation :
    dist (trial (m.join l) (w,v) F Δ y) (y + Δ • leading m l w v F) ≤
      |Δ| * ‖(m.join l).B (w,v)‖*(‖F‖*(‖m.A w‖*‖act l v y‖)) := by
  let u := act (m.join l) (w,v) y
  let T := (m.join l).B (w,v)
  have he : leading m l w v F = T (atPoint F (m.trans w)) := rfl
  have hd : ‖u - m.trans w‖ ≤ ‖m.A w‖*‖act l v y‖ := by
    rw [show u = _ from act_join m l w v y,act,add_sub_cancel_right]
    exact (m.A w).le_opNorm _
  rw [exact_trial,dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
    he,mul_assoc]
  change |Δ| * ‖T (atPoint F u) - T (atPoint F (m.trans w))‖ ≤ _
  rw [← map_sub]
  exact mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((atPoint_pair ..).trans
      (mul_le_mul_of_nonneg_left hd (norm_nonneg _))) (norm_nonneg _))) (abs_nonneg _)

end Motion

section Second

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q] {l : Paired.Action q μ z n}
    {w : W} {v : V} {F : Paired.Field E} {t a b c d β C : ℝ}

omit [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
lemma first_positive [Nontrivial E] (ht : 0 < t) (hf : F ≠ 0)
    (hw : w ∉ bad m F t a b) : first m w F ≠ 0 := by
  rw [← norm_pos_iff]
  have hp := inverse_positive m w
  exact (mul_pos (mul_pos ht hp) (norm_pos_iff.mpr hf)).trans
    (lt_of_not_ge fun h ↦ hw (Or.inl h))

lemma leading_lower (ht : 0 < t) (hc : 0 < c)
    (hw : w ∉ bad m F t a b)
    (hv : c*‖l.B v‖*‖first m w F‖ < ‖l.B v (first m w F)‖) :
    c*t*‖(m.join l).B (w,v)‖*‖F‖ < ‖leading m l w v F‖ := by
  have hu : t*‖m.B w‖*‖F‖ < ‖first m w F‖ := lt_of_not_ge fun h ↦ hw (Or.inl h)
  calc
    _ ≤ c*t*(‖l.B v‖*‖m.B w‖)*‖F‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((l.B v).opNorm_comp_le (m.B w)) (by positivity)) (norm_nonneg _)
    _ = c*‖l.B v‖*(t*‖m.B w‖*‖F‖) := by ring
    _ ≤ c*‖l.B v‖*‖first m w F‖ := mul_le_mul_of_nonneg_left hu.le (by positivity)
    _ < _ := hv

def Range (m : Paired.Action p μ z n) (l : Paired.Action q μ z n)
    (F : Paired.Field E) (w : W) (v : V) (lo a b : ℝ) : Prop :=
  lo*‖(m.join l).B (w,v)‖*‖F‖ < ‖leading m l w v F‖ ∧
  ‖leading m l w v F‖ ≤ ‖(m.join l).B (w,v)‖*((1+b)*‖F‖) ∧
  ∀ (y : E) (Δ : ℝ), dist (trial (m.join l) (w,v) F Δ y) (y+Δ • leading m l w v F) ≤
    |Δ| * ‖(m.join l).B (w,v)‖*(‖F‖*(a*‖act l v y‖))

theorem second [Nontrivial E] (hl : law.{u} μ z n β C)
    (l : Paired.Action q μ z n) (ht : 0 < t) (hc : 0 < c) (hf : F ≠ 0)
    (hw : w ∉ bad m F t a b) :
    q.real {v | ¬Range m l F w v (c*t) a b} ≤ C*c^β := by
  have ha : ‖m.A w‖ ≤ a := le_of_not_gt fun h ↦ hw (Or.inr (Or.inl h))
  have hb : ‖m.trans w‖ ≤ b := le_of_not_gt fun h ↦ hw (Or.inr (Or.inr h))
  apply le_trans _ (vector_tail hl l (first_positive ht hf hw) hc)
  refine measureReal_mono ?_
  intro v hv
  by_contra! h
  refine hv ⟨leading_lower ht hc hw (lt_of_not_ge h),?_,?_⟩
  · exact (leading_size m l w v F).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hb) (norm_nonneg _)) (norm_nonneg _))
  · intro y Δ
    exact (approximation m l w v F Δ y).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
        (norm_nonneg _)) (by positivity))

end Second

end Pullback
end
