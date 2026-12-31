import Alignment.Area

/-! # The area moment on actual independent words -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Alignment
open Paired Pullback
universe u

section Distortion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {T S : Endo E} {x : E} {α : ℝ}

def cost (T : Endo E) (x : E) := spread T / ‖T x‖^2

lemma cost_nn (T : Endo E) (x : E) : 0 ≤ cost T x :=
  div_nonneg (spread_nn T) (sq_nonneg _)

lemma cost_submul (S : Endo E) (T : Endo E) (x : E) :
    cost (S.comp T) x ≤ cost S (axis (T x)) * cost T x := by
  have he : S (T x) = ‖T x‖ • S (axis (T x)) := by rw [← map_smul,scale_axis]
  unfold cost
  rw [ContinuousLinearMap.comp_apply,he,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
    mul_pow,mul_comm (‖T x‖^2),div_mul_div_comm]
  exact div_le_div_of_nonneg_right (spread_submul S T) (by positivity)

lemma cost_power (S : Endo E) (T : Endo E) (x : E) (hα : 0 < α) :
    cost (S.comp T) x ^ α ≤ cost S (axis (T x)) ^ α * cost T x ^ α := by
  rw [← Real.mul_rpow (cost_nn _ _) (cost_nn _ _)]
  exact Real.rpow_le_rpow (cost_nn ..) (cost_submul S T x) hα.le

variable [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]

lemma cost_meas (x : E) : Measurable fun T : Endo E ↦ cost T x := by
  have hu : Continuous (fun L : Endo E ↦ ‖L x‖^2) := by fun_prop
  exact spread_lsc.measurable.div hu.measurable

end Distortion

section Condition

variable {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
    {p : Measure W} {q : Measure V} [SFinite p] [SFinite q]

lemma conditional {f : W × V → ℝ} {g : V → ℝ}
    (hf : Measurable f) (hn : ∀ u, 0 ≤ f u) (hg : Integrable g q)
    (h : ∀ v, Integrable (fun w ↦ f (w,v)) p ∧ (∫ w, f (w,v) ∂p) ≤ g v) :
    Integrable f (p.prod q) ∧ (∫ u, f u ∂p.prod q) ≤ ∫ v, g v ∂q := by
  have hi : Integrable (fun v ↦ ∫ w, f (w,v) ∂p) q :=
    hg.mono_nonneg hf.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ integral_nonneg (fun _ ↦ hn _))
      (ae_of_all _ fun v ↦ (h v).2)
  have hj : Integrable f (p.prod q) := by
    rw [integrable_prod_iff' hf.aestronglyMeasurable]
    refine ⟨ae_of_all _ (fun v ↦ (h v).1),?_⟩
    simp only [Real.norm_of_nonneg (hn _)]
    exact hi
  rw [integral_prod_symm _ hj]
  exact ⟨hj,integral_mono hi hg (fun v ↦ (h v).2)⟩

end Condition

section Test

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]

def Moment (m : Paired.Action p μ z n) (α r : ℝ) :=
  ∀ x : E, ‖x‖ = 1 → Integrable (fun w ↦ cost (m.dual w) x ^ α) p ∧
    (∫ w, cost (m.dual w) x ^ α ∂p) ≤ r

omit [IsProbabilityMeasure μ] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] [IsProbabilityMeasure p] in
lemma cost_exp (m : Paired.Action p μ z n) (hd : 1 < Module.finrank ℝ E)
    (hx : ‖x‖ = 1) (α : ℝ) (w : W) :
    cost (m.dual w) x ^ α = Real.exp (α * gain m x w) := by
  have h₁ := (m.plane hd w).1
  have h₂ := (m.dual_log w hx).1
  rw [cost,Real.rpow_def_of_pos (by positivity),Real.log_div h₁.ne' (by positivity),
    Real.log_pow,mul_comm _ α]
  simp [gain]

omit [IsProbabilityMeasure μ] [BorelSpace E] [BorelSpace (Endo E)] in
lemma powered (hm : Coeff m s) (hs : 0 < s) (hd : 1 < Module.finrank ℝ E)
    (hg : 0 < g) (h : ∀ x : E, ‖x‖ = 1 → (∫ w, gain m x w ∂p) ≤ -g) :
    ∃ α r : ℝ, 0 < α ∧ α ≤ 1 ∧ α ≤ s ∧ 0 < r ∧ r < 1 ∧ Moment m α r := by
  obtain ⟨α,r,h₀,h₁,hle,hr,hr',hc⟩ := common_power
    (fun w ↦ amount_big (m.A w) (m.B w) (m.trans w)) hs hm.moment hg
  refine ⟨α,(1+r)/2,h₀,h₁,hle,by positivity,by linarith,?_⟩
  intro x hx
  have hb (w) : |gain m x w| ≤ 4*Real.log (size m w) := by
    unfold gain
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith [(m.plane hd w).2,(m.dual_log w hx).2]
  obtain ⟨hi,he⟩ := hc _ hb (h x hx)
  simp_rw [cost_exp m hd hx]
  exact ⟨hi,he.trans (by linarith)⟩

end Test

section Iteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] [IsProbabilityMeasure p]
    [Nontrivial E] in
lemma dual_meas (hm : Measurable m.B) : Measurable m.dual := by
  letI := FiniteDimensional.complete ℝ E
  exact ContinuousLinearMap.adjoint.continuous.measurable.comp hm

omit [MeasurableSpace E] [BorelSpace E] in
lemma Moment.join (h₁ : Moment m α r) (h₂ : Moment l α t)
    (hm : Measurable (m.join l).B) (hα : 0 < α) :
    Moment (m.join l) α (r*t) := by
  letI := FiniteDimensional.complete ℝ E
  intro x hx
  let f (u : W × V) := cost ((m.join l).dual u) x ^ α
  let b (v : V) := cost (l.dual v) x ^ α
  have hm' : Measurable f := ((cost_meas x).comp (dual_meas hm)).pow_const α
  have hn (u) : 0 ≤ f u := Real.rpow_nonneg (cost_nn ..) _
  obtain ⟨hi,ht⟩ := h₂ x hx
  have hu (v : V) : Integrable (fun w ↦ f (w,v)) p ∧
      (∫ w, f (w,v) ∂p) ≤ r*b v := by
    have hb : 0 ≤ b v := Real.rpow_nonneg (cost_nn ..) _
    have hz := norm_pos_iff.mp (l.dual_log v hx).1
    obtain ⟨hi',he⟩ := h₁ _ (axis_unit hz)
    have hp (w : W) :
        f (w,v) ≤ cost (m.dual w) (axis (l.dual v x))^α * b v := by
      have hd : (m.join l).dual (w,v) = (m.dual w).comp (l.dual v) :=
        ContinuousLinearMap.adjoint_comp ..
      rw [show f (w,v) = cost ((m.join l).dual (w,v)) x ^ α from rfl,hd]
      exact cost_power _ _ _ hα
    have hj : Integrable (fun w ↦ f (w,v)) p :=
      (hi'.mul_const (b v)).mono_nonneg
        (hm'.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ hn _) (ae_of_all _ hp)
    refine ⟨hj,(integral_mono hj (hi'.mul_const (b v)) hp).trans ?_⟩
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right he hb
  obtain ⟨hh,hh'⟩ := conditional hm' hn (hi.const_mul r) hu
  have hr : 0 ≤ r := (integral_nonneg (fun _ ↦ Real.rpow_nonneg (cost_nn ..) _)).trans
    (h₁ _ hx).2
  refine ⟨hh,hh'.trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ht hr

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    [Nontrivial E] [IsProbabilityMeasure p] in
lemma Moment.rename (h : Moment m α r) {e : V ≃ᵐ W} (he : MeasurePreserving e q p) :
    Moment (rename m he) α r := by
  intro x hx
  exact ⟨he.integrable_comp_of_integrable (h x hx).1,
    (he.integral_comp' (fun w ↦ cost (m.dual w) x ^ α)).le.trans (h x hx).2⟩

theorem Moment.words (h : Moment m α r) (hm : Coeff m s) (hs : 0 < s)
    (hα : 0 < α) (k : ℕ) : Moment (word m k) α (r^k) := by
  letI := FiniteDimensional.complete ℝ E
  induction k with
  | zero =>
    intro x hx
    let T := ContinuousLinearMap.id ℝ E
    have he : ∀ w : Fin 0 → W, (word m 0).dual w = T := fun _ ↦ ContinuousLinearMap.adjoint_id
    simp_rw [he]
    refine ⟨integrable_const _,?_⟩
    rw [integral_const,probReal_univ,one_smul,pow_zero]
    apply Real.rpow_le_one (cost_nn ..) _ hα.le
    have hu := spread_op T hx
    simpa [cost,T,hx,ContinuousLinearMap.norm_id] using hu
  | succ k ih =>
    rw [pow_succ']
    exact (h.join ih (hm.join (word_coeff hm hs k) hs).mB hα).rename (splitLaw p k)

end Iteration

end Alignment
end
