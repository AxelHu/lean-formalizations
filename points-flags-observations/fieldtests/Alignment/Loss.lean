import Alignment.Products

/-! # Uniform power integrability of the dual norm loss -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Alignment
open Paired Pullback
universe u

section Split

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Endo E} {x y : E}

lemma axis_multiple {a : ℝ} (ha : 0 < a) (x : E) :
    axis (a • x) = axis x := by
  unfold axis
  rw [norm_smul,Real.norm_of_nonneg ha.le,smul_smul,mul_inv_rev,inv_mul_cancel_right₀ ha.ne']

def projection (T : Endo E) (x y : E) := inner ℝ (axis (T x)) (T y)
def remainder (T : Endo E) (x y : E) := T y - projection T x y • axis (T x)

lemma projection_bound (hx : T x ≠ 0) (hy : ‖y‖ = 1) :
    |projection T x y| ≤ ‖T‖ := by
  have he := abs_real_inner_le_norm (axis (T x)) (T y)
  rw [axis_unit hx,one_mul] at he
  exact he.trans ((T.le_opNorm _).trans_eq (by rw [hy,mul_one]))

lemma remainder_size (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ht : T x ≠ 0) :
    ‖remainder T x y‖ ≤ spread T / ‖T x‖ := by
  rw [le_div_iff₀ (norm_pos_iff.mpr ht),mul_comm,remainder,projection,residual (axis_unit ht),
    area_axis]
  exact spread_bound T _ _ hx hy

lemma split (T : Endo E) (x y : E) :
    T y = projection T x y • axis (T x) + remainder T x y :=
  (add_sub_cancel ..).symm

lemma image_bound [Nontrivial E] (hx : ‖x‖ = 1) (ht : T x ≠ 0) (S : Endo E) :
    ‖S.comp T‖ ≤ ‖T‖ * (‖S (T x)‖ / ‖T x‖) + ‖S‖ * (spread T / ‖T x‖) := by
  have hT := spread_nn T
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro y hy
  have he : ‖S (axis (T x))‖ = ‖S (T x)‖ / ‖T x‖ := by
    rw [axis,map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div]
  rw [ContinuousLinearMap.comp_apply,split T x y,map_add,map_smul]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,he]
  exact add_le_add (mul_le_mul_of_nonneg_right (projection_bound ht hy) (by positivity))
    ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (remainder_size hx hy ht) (norm_nonneg _)))

end Split

section Loss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : E} {S T : Endo E} {M α : ℝ}

def loss (T : Endo E) (x : E) := ‖T‖ / ‖T x‖

lemma loss_nn (T : Endo E) (x : E) : 0 ≤ loss T x := by unfold loss; positivity

lemma loss_meas [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] (x : E) :
    Measurable fun T : Endo E ↦ loss T x := by
  have hc : Continuous (fun L : Endo E ↦ ‖L x‖) := by fun_prop
  exact measurable_id.norm.div hc.measurable

lemma loss_step [Nontrivial E] (hx : ‖x‖ = 1) (ht : T x ≠ 0)
    (hu : ‖S‖ ≤ M) (hl : ‖T x‖ ≤ M * ‖S (T x)‖) :
    loss (S.comp T) x ≤ loss T x + M^2*cost T x := by
  have hp := norm_pos_iff.mpr ht
  have hm := (norm_nonneg _).trans hu
  have hs : 0 < ‖S (T x)‖ :=
    pos_of_mul_pos_right (hp.trans_le hl) hm
  unfold loss cost
  rw [ContinuousLinearMap.comp_apply,div_le_iff₀ hs,add_mul]
  apply (image_bound hx ht S).trans
  apply add_le_add
  · exact le_of_eq (by ring)
  have ha := spread_nn T
  calc
    _ ≤ M * (spread T / ‖T x‖) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = (M * spread T / ‖T x‖^2) * ‖T x‖ := by field_simp
    _ ≤ (M * spread T / ‖T x‖^2) * (M * ‖S (T x)‖) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

lemma loss_power [Nontrivial E] (hx : ‖x‖ = 1) (ht : T x ≠ 0)
    (hu : ‖S‖ ≤ M) (hl : ‖T x‖ ≤ M * ‖S (T x)‖)
    (hα : 0 < α) (hα' : α ≤ 1) :
    loss (S.comp T) x ^ α ≤ loss T x ^ α + M^(2*α)*cost T x ^ α := by
  have hm := (norm_nonneg _).trans hu
  have hr : (M^2)^α = M^(2*α) := by
    simpa using (Real.rpow_natCast_mul hm 2 α).symm
  rw [← hr,← Real.mul_rpow (sq_nonneg M) (cost_nn ..)]
  exact (Real.rpow_le_rpow (loss_nn ..) (loss_step hx ht hu hl) hα.le).trans
    (Real.rpow_add_le_add_rpow (loss_nn ..) (mul_nonneg (sq_nonneg M) (cost_nn ..)) hα.le hα')

end Loss

section Uniform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {D : ℝ}

def Protected (m : Paired.Action p μ z n) (α D : ℝ) :=
  ∀ x : E, ‖x‖ = 1 → Integrable (fun w ↦ loss (m.dual w) x ^ α) p ∧
    (∫ w, loss (m.dual w) x ^ α ∂p) ≤ D

def penalty (m : Paired.Action p μ z n) (α : ℝ) := ∫ w, size m w^(2*α) ∂p

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)]
    [BorelSpace (Endo E)] [Nontrivial E] [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
lemma penalty_nn (m : Paired.Action p μ z n) (α : ℝ) : 0 ≤ penalty m α :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (zero_le_one.trans (amount_big ..)) _

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    [Nontrivial E] [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
lemma dual_lower (m : Paired.Action p μ z n) (w : W) (x : E) :
    ‖x‖ ≤ size m w * ‖m.dual w x‖ := by
  letI := FiniteDimensional.complete ℝ E
  have h := (ContinuousLinearMap.adjoint (m.A w)).le_opNorm (m.dual w x)
  rw [m.dual_inv,ContinuousLinearMap.adjoint.norm_map] at h
  exact h.trans (mul_le_mul_of_nonneg_right (m.controls w).1 (norm_nonneg _))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma loss_join (m : Paired.Action p μ z n) (l : Paired.Action q μ z n)
    (hα : 0 < α) (hα' : α ≤ 1) (hx : ‖x‖ = 1) (w : W) (v : V) :
    loss ((m.join l).dual (w,v)) x ^ α ≤
      loss (l.dual v) x ^ α + size m w^(2*α) * cost (l.dual v) x ^ α := by
  letI := FiniteDimensional.complete ℝ E
  have hu : ‖m.dual w‖ ≤ size m w := by
    rw [Paired.Action.dual,ContinuousLinearMap.adjoint.norm_map]
    exact (m.controls w).2
  have hd : (m.join l).dual (w,v) = (m.dual w).comp (l.dual v) :=
    ContinuousLinearMap.adjoint_comp ..
  rw [hd]
  exact loss_power hx (norm_pos_iff.mp (l.dual_log v hx).1)
    hu (dual_lower m w _) hα hα'

omit [MeasurableSpace E] [BorelSpace E] in
theorem Protected.prepend (h : Protected l α D) (ht : Moment l α t)
    (hi : Integrable (fun w ↦ size m w^(2*α)) p) (hm : Measurable (m.join l).B)
    (hα : 0 < α) (hα' : α ≤ 1) : Protected (m.join l) α (D + penalty m α * t) := by
  intro x hx
  obtain ⟨hi₁,h₁⟩ := h _ hx
  obtain ⟨hi₂,h₂⟩ := ht _ hx
  let f (u : W × V) := loss ((m.join l).dual u) x ^ α
  have hf : Measurable f := ((loss_meas x).comp (dual_meas hm)).pow_const α
  have hn (u) : 0 ≤ f u := Real.rpow_nonneg (loss_nn ..) _
  have hc := hi₂.const_mul (penalty m α)
  have hp (v : V) : Integrable (fun w ↦ f (w,v)) p ∧ (∫ w, f (w,v) ∂p) ≤
      loss (l.dual v) x ^ α + penalty m α * cost (l.dual v) x ^ α := by
    have h₃ := integrable_const (μ := p) (loss (l.dual v) x ^ α)
    have h₄ := hi.mul_const (cost (l.dual v) x ^ α)
    have hm' : AEStronglyMeasurable (fun w ↦ f (w,v)) p :=
      (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have he (w) := loss_join m l hα hα' hx w v
    have hu : Integrable (fun w ↦ f (w,v)) p :=
      (h₃.add h₄).mono_nonneg hm' (ae_of_all _ fun _ ↦ hn _) (ae_of_all _ he)
    refine ⟨hu,(integral_mono hu (h₃.add h₄) he).trans_eq ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add h₃ h₄,integral_const,probReal_univ,one_smul,integral_mul_const,penalty]
  obtain ⟨hj,hj'⟩ := conditional hf hn (hi₁.add hc) hp
  refine ⟨hj,hj'.trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi₁ hc,integral_const_mul]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (penalty_nn _ _))

end Uniform

section AllLengths

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {D : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    [Nontrivial E] [IsProbabilityMeasure p] in
lemma Protected.rename (h : Protected m α D) {e : V ≃ᵐ W} (he : MeasurePreserving e q p) :
    Protected (rename m he) α D := by
  intro x hx
  exact ⟨he.integrable_comp_of_integrable (h x hx).1,
    (he.integral_comp' (fun w ↦ loss (m.dual w) x ^ α)).le.trans (h x hx).2⟩

theorem running_bound (h : Moment m α r) (hm : Coeff m s) (hs : 0 < s)
    (hα : 0 < α) (hα' : α ≤ 1) (ha : 2*α ≤ s) (hr : r < 1) (k : ℕ) :
    Protected (word m k) α (1+penalty m α*((1-r^k)/(1-r))) := by
  letI := FiniteDimensional.complete ℝ E
  induction k with
  | zero =>
    intro x hx
    have he : ∀ w : Fin 0 → W, (word m 0).dual w = ContinuousLinearMap.id ℝ E :=
      fun _ ↦ ContinuousLinearMap.adjoint_id
    simp [he,loss,hx,ContinuousLinearMap.norm_id]
  | succ k ih =>
    have hp := ih.prepend (h.words hm hs hα k) (hm.lower ha).moment
      (hm.join (word_coeff hm hs k) hs).mB hα hα'
    have he : 1+penalty m α*((1-r^k)/(1-r)) + penalty m α*r^k =
        1+penalty m α*((1-r^(k+1))/(1-r)) := by
      have hn := (sub_pos.mpr hr).ne'
      rw [pow_succ]
      field_simp
      ring
    rw [← he]
    exact hp.rename (splitLaw p k)

structure Rates (m : Paired.Action p μ z n) (α r D : ℝ) : Prop where
  pos : 0 < α
  small : α ≤ 1
  rate : 0 < r
  strict : r < 1
  finite : 0 < D
  area : ∀ k, Moment (word m k) α (r^k)
  loss : ∀ k, Protected (word m k) α D

theorem rates (hm : Coeff m s) (hs : 0 < s) (hd : 1 < Module.finrank ℝ E)
    (hg : 0 < g) (h : ∀ x : E, ‖x‖ = 1 → (∫ w, gain m x w ∂p) ≤ -g) :
    ∃ α r D : ℝ, Rates m α r D := by
  obtain ⟨α,r,h₀,h₁,hle,hr,hr',ht⟩ :=
    powered (hm.lower (half_le_self hs.le)) (half_pos hs) hd hg h
  have hp := penalty_nn m α
  have hu := sub_pos.mpr hr'
  refine ⟨α,r,1+penalty m α*(1/(1-r)),h₀,h₁,hr,hr',by positivity,ht.words hm hs h₀,?_⟩
  intro k x hx
  obtain ⟨hi,hb⟩ := running_bound ht hm hs h₀ h₁ (by linarith) hr' k x hx
  exact ⟨hi,hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hu.le) hp))⟩

end AllLengths

end Alignment
end
