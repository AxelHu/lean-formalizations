import Tempo.Laplace

/-! # Comparison with the largest stretch -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Tempo
open Paired Pullback Alignment
universe u

section Difference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}

omit [IsProbabilityMeasure μ] in
theorem loss_probability (h : Protected m α D)
    (hα : 0 < α) (hx : ‖x‖ = 1) (u : ℝ) :
    p.real {w | u < Real.log ‖m.B w‖ - stretch m x w} ≤ D*Real.exp (-u*α) := by
  have he := markov (fun w ↦ loss_nn (m.dual w) x) hα
    (Real.exp_pos u) (h x hx).1 (h x hx).2
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,div_eq_mul_inv,
    ← Real.exp_neg] at he
  rw [neg_mul]
  refine le_trans (measureReal_mono ?_) he
  intro w hw
  change u < _ at hw
  rw [log_loss m hx w] at hw
  have ht := (m.dual_log w hx).1
  have ht' : 0 < ‖m.dual w‖ := by
    have hl := (m.dual w).le_opNorm x
    rw [hx,mul_one] at hl
    exact ht.trans_le hl
  exact (Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log (div_pos ht' ht))

end Difference

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {c : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma mean_zero (m : Paired.Action p μ z n) (x : E) (hx : ‖x‖ = 1) :
    mean (word m 0) x = 0 := by
  letI := FiniteDimensional.complete ℝ E
  have he : ∀ w : Fin 0 → W, (word m 0).dual w = ContinuousLinearMap.id ℝ E :=
    fun _ ↦ ContinuousLinearMap.adjoint_id
  simp [mean,stretch,he,hx]

theorem mean_budget (hm : Coeff m s) (hs : 0 < s) (h : Rates m α r D)
    (hx : ‖x‖ = 1) (k : ℕ) :
    |mean (word m k) x| ≤ k*stepPrice m s α D := by
  induction k with
  | zero => simp [mean_zero m x hx]
  | succ k ih =>
    have hu := step_bound hm hs (h.loss k) h.pos hx
    have hb := abs_sub_le (mean (word m (k+1)) x) (mean (word m k) x) 0
    rw [sub_zero,sub_zero] at hb
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith

theorem operator_tail (hm : Coeff m s) (hs : 0 < s) (h : Rates m α r D)
    (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ k : ℕ, ∀ x : E, ‖x‖ = 1 →
    (words p k).real {w | k*ε < |Real.log ‖(word m k).B w‖ - mean (word m k) x|} ≤
      (2+D)*b^k := by
  obtain ⟨a,b,ha,hb,hb',hh⟩ := steps hm hs h (half_pos he)
  let u := -(ε/2)*α
  have hu : u < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (half_pos he)) h.pos
  refine ⟨max b (Real.exp u),hb.trans_le (le_max_left ..),
    max_lt hb' (Real.exp_lt_one_iff.mpr hu),?_⟩
  intro k x hx
  have h₁ := hh.prescribed ha hb hm hs k hx
  have h₂ := loss_probability (h.loss k) h.pos hx (k*(ε/2))
  rw [show -(k*(ε/2))*α = k*u by unfold u; ring,Real.exp_nat_mul] at h₂
  rw [add_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans
    (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb.le (le_max_left ..) _) two_pos.le))
      (h₂.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right ..) _) h.finite.le))))
  intro w hw
  simp only [mem_union,mem_setOf_eq]
  by_contra! hn
  change (k:ℝ)*ε < |_ - _| at hw
  have ho := stretch_upper (word m k) hx w
  have hh' := abs_lt.mp hn.1
  rcases lt_abs.mp hw with h₃|h₃ <;> linarith [hn.2]

end Operator

section DifferenceMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]

/-- The horizon d is arbitrary. The bound is the oscillation at length d
alone and does not grow with the common initial portion k. -/
lemma compare (hm : Coeff m s) (hs : 0 < s) (h : Rates m α r D)
    (d k : ℕ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |mean (word m (d+k)) y - mean (word m k) y - mean (word m d) x| ≤ D/α := by
  induction k generalizing y with
  | zero =>
    rw [mean_zero m y hy,sub_zero,Nat.add_zero]
    exact oscillation (word_coeff hm hs d) hs (h.loss d) h.pos hy hx
  | succ k ih =>
    rw [← Nat.add_assoc]
    obtain ⟨hi,he⟩ := expected_data hm hs (d+k) hy
    obtain ⟨hj,hf⟩ := expected_data hm hs k hy
    let c := mean (word m d) x
    let f := fun w ↦ (expected m (d+k) y w - expected m k y w) - c
    have h₀ : Integrable f p := (hi.sub hj).sub (integrable_const _)
    have hp (w) : |f w| ≤ D/α := by
      unfold f expected
      rw [add_sub_add_left_eq_sub]
      exact ih (after_unit m hy w)
    have hb : |∫ w, f w ∂p| ≤ ∫ _ : W, D/α ∂p :=
      (abs_integral_le_integral_abs ..).trans (integral_mono h₀.abs (integrable_const _) hp)
    unfold f at hb
    have h₁ : Integrable (fun w ↦ expected m (d+k) y w - expected m k y w) p := hi.sub hj
    rw [integral_sub h₁ (integrable_const _)] at hb
    rw [integral_sub hi hj,he,hf,integral_const,probReal_univ,one_smul,integral_const,
      probReal_univ,one_smul] at hb
    exact hb

end DifferenceMean

end Tempo
end
