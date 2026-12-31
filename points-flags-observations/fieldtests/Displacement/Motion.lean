import Displacement.Scale

/-! # Displacements on the near and far branches -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Displacement
open Paired Pullback Alignment Tempo Band
universe u

section Hit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w e x y z : E} {t u Δ Q X Y B J N : ℝ}

/-- Quantities read at the physical scale. The last coordinate t is the
actual log length, before dividing by the clock prediction. -/
def Motion (X N Δ Q : ℝ) (y e x : E) (t : ℝ) :=
  radius Δ Q N + dist x y ≤ X^2 * (radius Δ Q N * N) ∧
  ∃ s : ℝ, N/X^5 ≤ |s| ∧ t = Real.log |s| + Real.log (Q/N) ∧
      dist x (y + (radius Δ Q N * s) • e) ≤ radius Δ Q N

lemma hit (h : Scale X Y B J N) (hd : 0 < Δ) (hq : 0 < Q)
    (hl : Q/X^5 < ‖w‖) (hu : ‖w‖ ≤ Q*X)
    (hp : dist x (y + Δ • w) ≤ Δ*Q*(X/J))
    (ha : nearLine (axis w) e ≤ 3*(1/J)) :
    Motion X N Δ Q y e x (Real.log ‖w‖) := by
  have hx := h.x_pos
  have hn := h.n_pos
  have hj := h.j_pos
  have hw := (by positivity : 0 < Q/X^5).trans hl
  obtain ⟨s,hs,ht,h₁⟩ := orient hd y w e hq hn hw
  have hm := mul_pos hd hq
  constructor
  · have hu' : dist (y+Δ • w) y ≤ Δ*(Q*X) := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      exact mul_le_mul_of_nonneg_left hu hd.le
    calc
      _ ≤ radius Δ Q N + (Δ*Q*(X/J) + Δ*(Q*X)) :=
        add_le_add le_rfl ((dist_triangle ..).trans (add_le_add hp hu'))
      _ = Δ*Q*(1/N + X + X/J) := by unfold radius;ring
      _ ≤ Δ*Q*X^2 := mul_le_mul_of_nonneg_left h.coarse hm.le
      _ = _ := by rw [radius,div_mul_cancel₀ _ hn.ne',mul_comm]
  refine ⟨s,?_,ht,?_⟩
  · rw [hs,show N/X^5 = (Q/X^5)*N/Q by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl.le hn.le) hq.le
  have he : dist (y+Δ • w) (y+(radius Δ Q N*s) • e) ≤ Δ*(Q*X)*(3*(1/J)) := by
    rw [radius,h₁]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu hd.le) ha
      (le_min (norm_nonneg _) (norm_nonneg _)) (by positivity)
  apply (dist_triangle ..).trans ((add_le_add hp he).trans ?_)
  rw [show Δ*Q*(X/J) + Δ*(Q*X)*(3*(1/J)) = Δ*Q*(4*(X/J)) by ring]
  have hr : 4*(X/J) ≤ 1/N := by
    have := one_div_pos.mpr hn
    linarith [h.fraction]
  exact (mul_le_mul_of_nonneg_left hr hm.le).trans_eq (by rw [radius]; ring)

end Hit

section Trials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z n : Ω → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {m : Paired.Action p μ z n}
    {V : Type u} [MeasurableSpace V] {q : Measure V} [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n}
    {F : Paired.Field E} {e y : E} {w : W} {v : V}
    {X Y B J N Δ Q : ℝ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] in
theorem near_trial (h : Scale X Y B J N) (hd : 0 < Δ) (hq : 0 < Q)
    (hc : Clock Y Q ‖m.B w‖) (hf : ‖F‖ ≤ B/J) (hy : ‖act m w y‖ ≤ Y) :
    dist (trial m w F Δ y) y < radius Δ Q N :=
  (single_motion m w F Δ y).trans_lt (h.small hd hq hc (norm_nonneg _) hy (norm_nonneg _) hf)

theorem far_trial (h : Scale X Y B J N) (hd : 0 < Δ) (hq : 0 < Q)
    (hc : Clock Y Q ‖(m.join l).B (w,v)‖) (hf : 1/(B*X) ≤ ‖F‖) (hu : ‖F‖ ≤ B)
    (hr : Pullback.Range m l F w v ((1/X)*(B*(1/X))) (1/J) Y)
    (hy : ‖act l v y‖ ≤ Y) (he : nearLine (ray l v (first m w F)) e ≤ 3*(1/J)) :
    Motion X N Δ Q y e (trial (m.join l) (w,v) F Δ y)
      (Real.log ‖leading m l w v F‖) := by
  refine hit h hd hq (h.floor_size hq hc hf hr.1)
    (h.large hq hc (norm_nonneg _) hu hr.2.1) ?_ he
  exact (hr.2.2 y Δ).trans (h.error hd hq hc (norm_nonneg _) hy (norm_nonneg _) hu)

end Trials

end Displacement
end
