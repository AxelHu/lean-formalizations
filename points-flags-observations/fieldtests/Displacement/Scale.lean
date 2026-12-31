import Band.Endpoint

/-! # The scale rules, the clock and signed directions -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Displacement
open Paired Pullback Alignment Tempo Band
universe u

section Scale

variable {X Y B J N Δ Q t u v a b r : ℝ}

structure Scale (X Y B J N : ℝ) : Prop where
  base : 2 ≤ Y
  relation : X = Y^4
  fixed : 1 ≤ B
  allowance : B ≤ Y
  count : 1 ≤ N
  room : 16*X*N ≤ J

namespace Scale
variable (h : Scale X Y B J N)
include h

lemma y_one : 1 ≤ Y := one_le_two.trans h.base
lemma y_pos : 0 < Y := zero_lt_one.trans_le h.y_one
lemma x_large : 2 ≤ X := h.base.trans (by
  rw [h.relation]
  exact le_self_pow₀ h.y_one (by decide))
lemma x_one : 1 ≤ X := one_le_two.trans h.x_large
lemma x_pos : 0 < X := zero_lt_one.trans_le h.x_one
lemma n_pos : 0 < N := zero_lt_one.trans_le h.count
lemma b_pos : 0 < B := zero_lt_one.trans_le h.fixed
lemma j_pos : 0 < J := (mul_pos (mul_pos (by norm_num) h.x_pos) h.n_pos).trans_le h.room

lemma upper : Y*((1+Y)*B) ≤ X := by
  have hY := h.y_one
  have hp := h.y_pos
  have hb := h.b_pos
  rw [h.relation,show Y^4 = Y*(Y^2*Y) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (by nlinarith [h.base]) h.allowance hb.le (sq_nonneg _)) hp.le

lemma residual : Y*(B*((1/J)*Y)) ≤ X/J := by
  have hY := h.y_one
  have hp := h.y_pos
  rw [show Y*(B*((1/J)*Y)) = Y*(Y*B)/J by ring]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) h.b_pos.le)
    hp.le).trans h.upper) h.j_pos.le

lemma fraction : X/J ≤ 1/N/16 := by
  rw [div_le_div_iff₀ h.j_pos (by norm_num),div_mul_eq_mul_div,one_mul,
    le_div_iff₀ h.n_pos]
  exact le_trans (le_of_eq (by ring)) h.room

lemma coarse : 1/N + X + X/J ≤ X^2 := by
  have ht : 1/N ≤ 1 := div_le_self zero_le_one h.count
  have hr := h.fraction
  nlinarith [h.x_large]

end Scale

end Scale

section Prices

variable {X Y B J N Δ Q t u v a b r : ℝ}

def radius (Δ Q N : ℝ) := Δ*Q/N

structure Clock (Y Q u : ℝ) : Prop where
  low : Q/Y ≤ u
  high : u ≤ Q*Y

namespace Scale
variable (h : Scale X Y B J N)
include h

lemma mesh : X/J < 1/N := by
  have hn : 0 < 1/N := one_div_pos.mpr h.n_pos
  exact h.fraction.trans_lt (by linarith)

lemma small (hd : 0 < Δ) (hq : 0 < Q) (hc : Clock Y Q u)
    (hv : 0 ≤ v) (hv' : v ≤ Y) (ha : 0 ≤ a) (ha' : a ≤ B/J) :
    |Δ| * u * ((1+v)*a) < radius Δ Q N := by
  have hp := h.y_pos
  have hb := h.b_pos
  have hj := h.j_pos
  rw [abs_of_pos hd]
  calc
    _ ≤ Δ*(Q*Y)*((1+Y)*(B/J)) := by
      gcongr
      exact hc.high
    _ = Δ*Q*(Y*((1+Y)*B)/J) := by ring
    _ ≤ Δ*Q*(X/J) := by gcongr;exact h.upper
    _ < Δ*Q*(1/N) := mul_lt_mul_of_pos_left h.mesh (mul_pos hd hq)
    _ = _ := by unfold radius; ring

lemma large (hq : 0 < Q) (hc : Clock Y Q u) (ha : 0 ≤ a) (ha' : a ≤ B)
    (hv : v ≤ u*((1+Y)*a)) : v ≤ Q*X := by
  have hy := h.y_pos
  refine hv.trans ((mul_le_mul hc.high
    (mul_le_mul_of_nonneg_left ha' (by positivity)) (by positivity) (by positivity)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h.upper hq.le

lemma error (hd : 0 < Δ) (hq : 0 < Q) (hc : Clock Y Q u)
    (hv : 0 ≤ v) (hv' : v ≤ Y) (ha : 0 ≤ a) (ha' : a ≤ B) :
    |Δ| * u*(a*((1/J)*v)) ≤ Δ*Q*(X/J) := by
  have hp := h.y_pos
  have hb := h.b_pos
  have hj := h.j_pos
  rw [abs_of_pos hd]
  calc
    _ ≤ Δ*(Q*Y)*(B*((1/J)*Y)) := by
      gcongr
      exact hc.high
    _ = Δ*Q*(Y*(B*((1/J)*Y))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.residual (mul_pos hd hq).le

lemma floor_size (hq : 0 < Q) (hc : Clock Y Q u)
    (ha : 1/(B*X) ≤ a)
    (hv : (1/X)*(B*(1/X))*u*a < v) : Q/X^5 < v := by
  have hp := h.y_pos
  have hb := h.b_pos
  have hx := h.x_pos
  have hl : Y ≤ X^2 :=
    (le_self_pow₀ h.y_one (by decide : 8 ≠ 0)).trans_eq (by rw [h.relation,← pow_mul])
  have hu := (div_pos hq hp).le.trans hc.low
  have : 0 ≤ a := (by positivity : 0 ≤ 1/(B*X)).trans ha
  calc
    _ = (1/X)*(B*(1/X))*(Q/X^2)*(1/(B*X)) := by field_simp
    _ ≤ (1/X)*(B*(1/X))*u*a := by
      have ht := (div_le_div_of_nonneg_left hq.le hp hl).trans hc.low
      gcongr
    _ < _ := hv

end Scale

end Prices

section Orient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w e x y z : E} {t u Δ Q X Y B J N : ℝ}

lemma slide (x y z : E) (t : ℝ) : dist (x+t • y) (x+t • z) = |t| * ‖y-z‖ := by
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs]

lemma place (hd : 0 < Δ) (x w e : E) :
    ∃ u : ℝ, |u| = ‖w‖ ∧
      dist (x+Δ • w) (x+(Δ*u) • e) = Δ*‖w‖*nearLine (axis w) e := by
  have he : Δ • w = (Δ*‖w‖) • axis w := by rw [mul_smul,scale_axis]
  have hn := mul_nonneg hd.le (norm_nonneg w)
  rcases le_total ‖axis w-e‖ ‖axis w+e‖ with hp|hp
  · refine ⟨‖w‖,abs_of_nonneg (norm_nonneg _),?_⟩
    rw [he,slide,abs_of_nonneg hn,nearLine,min_eq_left hp]
  refine ⟨-‖w‖, by rw [abs_neg,abs_of_nonneg (norm_nonneg _)],?_⟩
  rw [he,mul_neg,neg_smul,← smul_neg,slide,abs_of_nonneg hn,sub_neg_eq_add,
    nearLine,min_eq_right hp]

lemma orient (hd : 0 < Δ) (x w e : E) (hQ : 0 < Q) (hN : 0 < N) (hw : 0 < ‖w‖) :
    ∃ s : ℝ, |s| = ‖w‖ * N/Q ∧ Real.log ‖w‖ = Real.log |s| + Real.log (Q/N) ∧
      dist (x+Δ • w) (x+(Δ*Q/N*s) • e) = Δ*‖w‖*nearLine (axis w) e := by
  obtain ⟨u,h,h'⟩ := place hd x w e
  have he : |u*N/Q| = ‖w‖*N/Q := by
    rw [abs_div,abs_mul,h,abs_of_pos hN,abs_of_pos hQ]
  refine ⟨u*N/Q,he,?_,?_⟩
  · rw [he,← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [show Δ*Q/N*(u*N/Q) = Δ*u by field_simp,h']

end Orient

end Displacement
end
