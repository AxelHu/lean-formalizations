import Tempo.Word

/-! # Uniform oscillation and centered increments -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Tempo
open Paired Pullback Alignment
universe u

section Oscillation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}
    [MeasurableSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]

omit [IsProbabilityMeasure μ] [MeasurableSpace E] [MeasurableSpace (Endo E)]
    [BorelSpace (Endo E)] [IsProbabilityMeasure p] in
lemma stretch_upper (m : Paired.Action p μ z n) (hx : ‖x‖ = 1) (w : W) :
    stretch m x w ≤ Real.log ‖m.B w‖ := by
  letI := FiniteDimensional.complete ℝ E
  apply Real.log_le_log (m.dual_log w hx).1
  exact ((m.dual w).le_opNorm _).trans_eq (by rw [hx,mul_one,
    Paired.Action.dual,ContinuousLinearMap.adjoint.norm_map])

omit [IsProbabilityMeasure μ] [MeasurableSpace E] [MeasurableSpace (Endo E)]
    [BorelSpace (Endo E)] [IsProbabilityMeasure p] in
lemma log_loss (m : Paired.Action p μ z n) (hx : ‖x‖ = 1) (w : W) :
    Real.log ‖m.B w‖ - stretch m x w = Real.log (loss (m.dual w) x) := by
  letI := FiniteDimensional.complete ℝ E
  have hu := (m.dual w).le_opNorm x
  rw [hx,mul_one] at hu
  have hp := (m.dual_log w hx).1
  rw [loss,Real.log_div (hp.trans_le hu).ne' hp.ne',stretch,
    Paired.Action.dual,ContinuousLinearMap.adjoint.norm_map]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] in
lemma mean_le (hm : Coeff m s) (hs : 0 < s)
    (h : Protected m α D) (hα : 0 < α) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    mean m x - mean m y ≤ D/α := by
  have hi := int_stretch hm hs hx
  have hj := int_stretch hm hs hy
  obtain ⟨hl,hb⟩ := h y hy
  unfold mean
  rw [← integral_sub hi hj]
  apply le_trans _ (div_le_div_of_nonneg_right hb hα.le)
  rw [← integral_div]
  refine integral_mono (hi.sub hj) (hl.div_const α) ?_
  intro w
  exact (sub_le_sub (stretch_upper m hx w) le_rfl).trans (by
    rw [log_loss m hy]
    exact Real.log_le_rpow_div (loss_nn _ _) hα)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] in
lemma oscillation (hm : Coeff m s) (hs : 0 < s)
    (h : Protected m α D) (hα : 0 < α) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |mean m x - mean m y| ≤ D/α :=
  abs_sub_le_iff.mpr ⟨mean_le hm hs h hα hx hy,mean_le hm hs h hα hy hx⟩

end Oscillation

section Drift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]

def expected (m : Paired.Action p μ z n) (k : ℕ) (x : E) (w : W) :=
  stretch m x w + mean (word m k) (after m w x)

lemma expected_section (hm : Coeff m s) (hs : 0 < s) (k : ℕ) (hx : ‖x‖ = 1) (w : W) :
    (∫ v, stretch ((word m k).join m) x (v,w) ∂words p k) = expected m k x w := by
  have hi := int_stretch (word_coeff hm hs k) hs (after_unit m hx w)
  simp_rw [stretch_join _ _ hx]
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  rfl

lemma expected_data (hm : Coeff m s) (hs : 0 < s) (k : ℕ) (hx : ‖x‖ = 1) :
    Integrable (expected m k x) p ∧ (∫ w, expected m k x w ∂p) = mean (word m (k+1)) x := by
  let f := stretch ((word m k).join m) x
  have hi := int_stretch ((word_coeff hm hs k).join hm hs) hs hx
  have he : expected m k x = fun w ↦ ∫ v, f (v,w) ∂words p k :=
    funext fun w ↦ (expected_section hm hs k hx w).symm
  rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_prod_symm f hi,← (unlast_law p k).integral_comp' f,mean]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by simp only [f,stretch,last_dual])

end Drift

section Increment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]

def stepPrice (m : Paired.Action p μ z n) (s α D : ℝ) :=
  (∫ w, size m w^s ∂p)/s + D/α

def change (m : Paired.Action p μ z n) (k : ℕ) (x : E) (w : W) :=
  expected m k x w - mean (word m (k+1)) x

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma price_pos (m : Paired.Action p μ z n) (hs : 0 < s) (hα : 0 < α) (hd : 0 < D) :
    0 < stepPrice m s α D := by
  have ht : 0 ≤ ∫ w, size m w^s ∂p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (zero_le_one.trans (amount_big ..)) _
  exact add_pos_of_nonneg_of_pos (div_nonneg ht hs.le) (div_pos hd hα)

lemma before_centre (hm : Coeff m s) (hs : 0 < s)
    (h : Protected (word m k) α D) (hα : 0 < α) (hx : ‖x‖ = 1) (w : W) :
    |expected m k x w - mean (word m k) x| ≤ Real.log (size m w) + D/α := by
  rw [expected,add_sub_assoc]
  exact (abs_add_le ..).trans (add_le_add (m.dual_log w hx).2
    (oscillation (word_coeff hm hs k) hs h hα (after_unit m hx w) hx))

lemma step_bound (hm : Coeff m s) (hs : 0 < s)
    (h : Protected (word m k) α D) (hα : 0 < α) (hx : ‖x‖ = 1) :
    |mean (word m (k+1)) x - mean (word m k) x| ≤ stepPrice m s α D := by
  obtain ⟨hi,he⟩ := expected_data hm hs k hx
  let c := mean (word m k) x
  have h₀ := integrable_const (μ := p) c
  have h₁ := integrable_const (μ := p) (D/α)
  have h₂ := hm.moment.div_const s
  have h₃ := hi.sub h₀
  have hu : |∫ w, expected m k x w - c ∂p| ≤ ∫ w, size m w^s / s + D/α ∂p := by
    apply (abs_integral_le_integral_abs ..).trans
    refine integral_mono h₃.abs (h₂.add h₁) ?_
    intro w
    exact (before_centre hm hs h hα hx w).trans
      (add_le_add (Real.log_le_rpow_div (zero_le_one.trans (amount_big ..)) hs) le_rfl)
  rw [integral_sub hi h₀,integral_const,probReal_univ,one_smul,he,
    integral_add h₂ h₁,integral_div,integral_const,probReal_univ,one_smul] at hu
  exact hu

lemma change_data (hm : Coeff m s) (hs : 0 < s)
    (h : Protected (word m k) α D) (hα : 0 < α) (hx : ‖x‖ = 1) :
    Integrable (change m k x) p ∧ (∫ w, change m k x w ∂p) = 0 ∧
    ∀ w, |change m k x w| ≤ Real.log (size m w) + D/α + stepPrice m s α D := by
  obtain ⟨hi,he⟩ := expected_data hm hs k hx
  refine ⟨hi.sub (integrable_const _),?_,?_⟩
  · unfold change
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,he,sub_self]
  intro w
  refine (abs_sub_le _ (mean (word m k) x) _).trans
    (add_le_add (before_centre hm hs h hα hx w) ?_)
  rw [abs_sub_comm]
  exact step_bound hm hs h hα hx

end Increment

end Tempo
end
