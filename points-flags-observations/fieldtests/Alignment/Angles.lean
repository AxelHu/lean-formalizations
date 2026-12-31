import Alignment.Loss

/-! # Non-concentration and synchronization for inverse images -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Alignment
open Paired Pullback
universe u

section Read

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Endo E} {x y : E}

lemma read_dual (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ht : T y ≠ 0) :
    ‖ContinuousLinearMap.adjoint T x‖ ≤
      ‖T‖ * |inner ℝ x (axis (T y))| + spread T / ‖T y‖ := by
  let z := ContinuousLinearMap.adjoint T x
  letI : Nontrivial E := ⟨⟨x,0,norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)⟩⟩
  have hn := spread_nn T
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz,norm_zero]
    positivity
  have hu := axis_unit hz
  calc
    _ = |inner ℝ x (T (axis z))| := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      change ‖z‖ = |inner ℝ z (axis z)|
      rw [read_axis,abs_of_nonneg (norm_nonneg _)]
    _ ≤ _ := by
      rw [split T y (axis z),inner_add_right,real_inner_smul_right]
      apply (abs_add_le ..).trans
      rw [abs_mul]
      refine add_le_add (mul_le_mul_of_nonneg_right (projection_bound ht hu) (abs_nonneg _)) ?_
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hx,one_mul]
      exact remainder_size hy hu ht

lemma read_lower {t : ℝ} (ht : 0 < t) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h₁ : t*‖T‖ < ‖T y‖)
    (h₂ : 2*t*‖T‖ < ‖ContinuousLinearMap.adjoint T x‖)
    (h₃ : spread T ≤ t^2*‖T‖^2) : t < |inner ℝ x (axis (T y))| := by
  have hp := (mul_nonneg ht.le (norm_nonneg _)).trans_lt h₁
  have he : spread T / ‖T y‖ ≤ t*‖T‖ := by
    rw [div_le_iff₀ hp]
    exact h₃.trans ((by rw [← mul_pow,sq] : t^2*‖T‖^2 ≤ t*‖T‖*(t*‖T‖)).trans
      (mul_le_mul_of_nonneg_left h₁.le (by positivity)))
  have ha := read_dual hx hy (norm_pos_iff.mp hp)
  by_contra! hb
  linarith [mul_le_mul_of_nonneg_left hb (norm_nonneg T)]

end Read

section Lock

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {T : Endo E} {t : ℝ}

lemma normalized_area (x y : E) :
    ‖x‖ * ‖y‖ * area (axis x) (axis y) = area x y := by
  simpa only [scale_axis] using
    (area_scale (norm_nonneg x) (norm_nonneg y) (axis x) (axis y)).symm

lemma align (ht : 0 < t)
    (h₁ : t*‖T‖*‖x‖ < ‖T x‖) (h₂ : t*‖T‖*‖y‖ < ‖T y‖)
    (h₃ : spread T ≤ t^3*‖T‖^2) :
    nearLine (axis (T x)) (axis (T y)) ≤ 2*t := by
  have hp := (show 0 ≤ t*‖T‖*‖x‖ by positivity).trans_lt h₁
  have hq := (show 0 ≤ t*‖T‖*‖y‖ by positivity).trans_lt h₂
  have ha : area (axis (T x)) (axis (T y)) ≤ t := by
    apply le_of_mul_le_mul_left _ (mul_pos hp hq)
    rw [normalized_area]
    apply ((spread_bound T).all x y).trans
    calc
      _ ≤ (t^3*‖T‖^2)*(‖x‖*‖y‖) :=
        mul_le_mul h₃ (area_bound ..) (area_nonneg ..) (by positivity)
      _ = t*‖T‖*‖x‖*(t*‖T‖*‖y‖)*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h₁.le h₂.le (by positivity) hp.le) ht.le
  have hd := close_sign (axis_unit (norm_pos_iff.mp hp)) (axis_unit (norm_pos_iff.mp hq))
  exact le_trans (min_le_iff.mpr hd) (mul_le_mul_of_nonneg_left ha (by norm_num))

end Lock

section Tails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D C β b : ℝ} {k : ℕ}

omit [IsProbabilityMeasure μ] [Nontrivial E] in
lemma Protected.tail (h : Protected m α D) (hα : 0 < α) (ht : 0 < t) (hx : ‖x‖ = 1) :
    p.real {w | ‖m.dual w x‖ ≤ t * ‖m.B w‖} ≤ D*(2*t)^α := by
  letI := FiniteDimensional.complete ℝ E
  have hh := markov (fun w ↦ loss_nn (m.dual w) x) hα
    (show 0 < (2*t)⁻¹ by positivity) (h _ hx).1 (h _ hx).2
  rw [Real.inv_rpow (by positivity),div_inv_eq_mul] at hh
  refine le_trans (measureReal_mono ?_) hh
  intro w hw
  have hp := (m.dual_log w hx).1
  change ‖m.dual w x‖ ≤ _ at hw
  change (2*t)⁻¹ < ‖m.dual w‖ / ‖m.dual w x‖
  rw [inv_lt_iff_one_lt_mul₀ (by positivity),mul_comm,← mul_div_assoc,one_lt_div hp]
  have he : ‖m.dual w‖ = ‖m.B w‖ := ContinuousLinearMap.adjoint.norm_map _
  rw [he]
  linarith

omit [IsProbabilityMeasure μ] in
lemma Moment.tail (h : Moment m α r) (hα : 0 < α) (ht : 0 < t) :
    p.real {w | t*‖m.B w‖^2 < spread (m.B w)} ≤ r/t^α := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨x⟩ : Nonempty (UnitProbe E) := have_probe
  have hx := x.property
  have hh := markov (fun w ↦ cost_nn (m.dual w) x.val) hα ht (h x hx).1 (h x hx).2
  refine le_trans (measureReal_mono ?_) hh
  intro w hw
  have hp := (m.dual_log w hx).1
  have hu := (m.dual w).le_opNorm x.val
  change t < spread (m.dual w) / ‖m.dual w x.val‖^2
  rw [lt_div_iff₀ (by positivity),show spread (m.dual w) = spread (m.B w) from dual_eq _]
  rw [hx,mul_one,show ‖m.dual w‖ = ‖m.B w‖ from ContinuousLinearMap.adjoint.norm_map _] at hu
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 2) ht.le).trans_lt hw

end Tails

section Direction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D C β b : ℝ} {k : ℕ}

lemma three {U V S D : Set W} {e f g : ℝ}
    (h₁ : p.real U ≤ e) (h₂ : p.real V ≤ f) (h₃ : p.real S ≤ g)
    (h : ∀ w, w ∉ U → w ∉ V → w ∉ S → w ∉ D) : p.real D ≤ e + f + g := by
  have hi : D ⊆ (U ∪ V) ∪ S := by
    intro w hw
    by_contra! hh
    exact h w (fun hu ↦ hh (.inl (.inl hu))) (fun hv ↦ hh (.inl (.inr hv)))
      (fun hs ↦ hh (.inr hs)) hw
  exact (measureReal_mono hi).trans ((measureReal_union_le ..).trans
    (add_le_add ((measureReal_union_le ..).trans (add_le_add h₁ h₂)) h₃))

def ray (m : Paired.Action p μ z n) (w : W) (x : E) := axis (m.B w x)

theorem Rates.same (h : Rates m α r D) (hl : law.{u} μ z n β C)
    (hx : x ≠ 0) (hy : y ≠ 0) (ht : 0 < t) (k : ℕ) :
    (words p k).real {w | 2*t < nearLine (ray (word m k) w x) (ray (word m k) w y)} ≤
      C*t^β+C*t^β+r^k/(t^3)^α := by
  refine three (vector_tail hl (word m k) hx ht) (vector_tail hl (word m k) hy ht)
    ((h.area k).tail h.pos (pow_pos ht 3)) ?_
  intro w hv hu hw
  exact not_lt.mpr (align ht (lt_of_not_ge hv) (lt_of_not_ge hu) (le_of_not_gt hw))

theorem Rates.strip (h : Rates m α r D) (hl : law.{u} μ z n β C)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ht : 0 < t) (k : ℕ) :
    (words p k).real {w | |inner ℝ x (ray (word m k) w y)| ≤ t} ≤
      C*t^β + D*(2*(2*t))^α + r^k/(t^2)^α := by
  have h₀ := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  refine three (vector_tail hl (word m k) h₀ ht)
    ((h.loss k).tail h.pos (mul_pos two_pos ht) hx)
    ((h.area k).tail h.pos (pow_pos ht 2)) ?_
  intro w hv hu hw
  have he : t*‖(word m k).B w‖ < ‖(word m k).B w y‖ := by
    apply lt_of_not_ge
    simpa only [mem_setOf_eq,hy,mul_one] using hv
  exact not_le.mpr (read_lower ht hx hy he (lt_of_not_ge hu) (le_of_not_gt hw))

end Direction

section Early

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D C β b : ℝ} {k : ℕ} {i A : ℕ}

lemma geom (hr : 0 < r) (hr' : r < 1) (ht : 0 < t)
    (hj : r^A ≤ (1/2)*t^α) (hk : A*i ≤ k) :
    r^k / (t^i)^α ≤ (1/2)^i := by
  rw [div_le_iff₀ (by positivity)]
  have he := pow_le_pow_of_le_one hr.le hr'.le hk
  rw [pow_mul] at he
  have hu := he.trans (pow_le_pow_left₀ (by positivity) hj i)
  rwa [mul_pow,Real.rpow_pow_comm ht.le] at hu

structure Estimates (m : Paired.Action p μ z n) (t : ℝ) (A : ℕ) (M b : ℝ) : Prop where
  mult : 0 < A
  pos : 0 < M
  rate : 0 < b
  decay : b < 1
  couple : ∀ i k : ℕ, A*i ≤ k → ∀ x y : E, x ≠ 0 → y ≠ 0 →
    (words p k).real {w | 2*t^i < nearLine (ray (word m k) w x) (ray (word m k) w y)}
      ≤ M*b^i
  avoid : ∀ i k : ℕ, A*i ≤ k → ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
    (words p k).real {w | |inner ℝ x (ray (word m k) w y)| ≤ t^i} ≤ M*b^i

theorem Rates.estimates (h : Rates m α r D) (hl : law.{u} μ z n β C)
    (hβ : 0 < β) (hc : 0 < C) (ht : 0 < t) (ht' : t < 1) :
    ∃ (A : ℕ) (M b : ℝ), Estimates m t A M b := by
  have hd := h.finite
  obtain ⟨A,ha,h₀⟩ := multiplier h.strict (pow_pos ht 3) α
  let b := errorRatio t t β α
  have hb : 0 < b := ratio_pos ht _ _ _
  have hb' : b < 1 := ratio_lt ht ht' ht ht' hβ h.pos
  let M := C + (C + D*4^α) + 1
  have hu (i : ℕ) : C*(t^i)^β ≤ C*b^i := by
    rw [← Real.rpow_pow_comm ht.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((le_max_left ..).trans (le_max_left ..)) _) hc.le
  have hv (i k : ℕ) (hk : A*i ≤ k) : r^k / ((t^i)^3)^α ≤ b^i := by
    rw [pow_right_comm t i 3]
    exact (geom h.rate h.strict (pow_pos ht 3) h₀ hk).trans
      (pow_le_pow_left₀ (by norm_num) ((le_max_right ..).trans (le_max_left ..)) _)
  refine ⟨A,M,b,ha,by unfold M; positivity,hb,hb',?_,?_⟩
  · intro i k hk x y hx hy
    apply (h.same hl hx hy (pow_pos ht i) k).trans
    unfold M
    rw [add_mul,add_mul,one_mul]
    exact add_le_add (add_le_add (hu i) ((hu i).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))))
      (hv i k hk)
  · intro i k hk x y hx hy
    apply (h.strip hl hx hy (pow_pos ht i) k).trans
    unfold M
    rw [add_mul,add_mul,one_mul]
    refine add_le_add (add_le_add (hu i) ?_) (le_trans ?_ (hv i k hk))
    · rw [show 2*(2*t^i) = 4*t^i by ring,Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_pow_comm ht.le,← mul_assoc]
      exact mul_le_mul (le_add_of_nonneg_left hc.le)
        (pow_le_pow_left₀ (by positivity) (le_max_right ..) _) (by positivity) (by positivity)
    · refine div_le_div_of_nonneg_left (by have := h.rate; positivity) (by positivity)
        (Real.rpow_le_rpow (by positivity) ?_ h.pos.le)
      exact pow_le_pow_of_le_one (by positivity) (pow_le_one₀ ht.le ht'.le) (by decide)

end Early

end Alignment
end
