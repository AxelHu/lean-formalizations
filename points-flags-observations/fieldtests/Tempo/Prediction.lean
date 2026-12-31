import Tempo.Rate

/-! # A dyadic prediction and the limit of the means -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Tempo
open Paired Pullback Alignment
universe u

section Binary

variable {H τ L c y : ℝ} {i k : ℕ}

def tick (L : ℝ) (k : ℕ) : ℤ := ⌊k*L/Real.log 2⌋

lemma two_log : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma tick_cost (hL : 0 ≤ L) (k : ℕ) :
    0 ≤ tick L k ∧ (tick L k:ℝ) ≤ k*(L/Real.log 2) := by
  have hl := two_log
  refine ⟨Int.floor_nonneg.mpr (by positivity),?_⟩
  rw [← mul_div_assoc]
  exact Int.floor_le _

lemma round_cost (L : ℝ) (k : ℕ) :
    |k*L/Real.log 2 - tick L k| ≤ 1 := by
  rw [tick,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (k*L/Real.log 2)]

def budget (τ H : ℝ) := τ * Real.log 2 / (4*H)

lemma budget_pos (ht : 0 < τ) (hh : 0 < H) : 0 < budget τ H :=
  div_pos (mul_pos ht two_log) (by positivity)

lemma large (ht : 0 < τ) (c : ℝ) :
    ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i → c + Real.log 2 ≤ (i:ℝ)*(τ*Real.log 2/4) := by
  have hl := two_log
  obtain ⟨i₀,h⟩ := exists_nat_gt ((c+Real.log 2)/(τ*Real.log 2/4))
  exact ⟨i₀,fun i hi ↦ (div_le_iff₀ (by positivity)).mp (h.le.trans (Nat.cast_le.mpr hi))⟩

lemma binary_error (ht : 0 < τ) (hh : 0 < H)
    (hi : c+Real.log 2 ≤ (i:ℝ)*(τ*Real.log 2/4))
    (hk : (k:ℝ) ≤ H*i) (hy : |y-k*L| ≤ k*budget τ H+c) :
    |y/Real.log 2-tick L k| ≤ τ*i/2 := by
  have hl := two_log
  have hm : k*budget τ H ≤ (i:ℝ)*(τ*Real.log 2/4) := by
    apply (mul_le_mul_of_nonneg_right hk (budget_pos ht hh).le).trans_eq
    unfold budget
    field_simp
  apply (abs_sub_le _ (k*L/Real.log 2) _).trans
  rw [← sub_div,abs_div,abs_of_pos hl]
  apply (add_le_add (div_le_div_of_nonneg_right hy hl.le) (round_cost L k)).trans
  rw [← le_sub_iff_add_le,div_le_iff₀ hl]
  linarith

end Binary

section Prediction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    [Nontrivial E] {L c H τ : ℝ} {i : ℕ}

def miss (m : Paired.Action p μ z n) (j : ℤ) (τ : ℝ) (i : ℕ) :=
  {w | τ*i/2 < |Real.log ‖m.B w‖ / Real.log 2 - j|}

def Predict (m : Paired.Action p μ z n) (L : ℝ) :=
  ∀ τ H : ℝ, 0 < τ → 0 < H →
  ∃ (i₀ : ℕ) (K b : ℝ), 0 < K ∧ 0 < b ∧ b < 1 ∧
    ∀ i : ℕ, i₀ ≤ i → ∀ k : ℕ, i ≤ k → (k:ℝ) ≤ H*i →
      (words p k).real (miss (word m k) (tick L k) τ i) ≤ K*b^i

theorem predict (hm : Coeff m s) (hs : 0 < s) (h : Rates m α r D)
    (hL : Slope m L c) : Predict m L := by
  intro τ H ht hh
  obtain ⟨b,hb,hb',hp⟩ := exponential hm hs h hL (budget_pos ht hh)
  obtain ⟨i₀,hi⟩ := large ht c
  have hk := add_pos two_pos h.finite
  refine ⟨i₀,2+D,b,hk,hb,hb',?_⟩
  intro i hii k hi' hk'
  refine (measureReal_mono ?_).trans ((hp k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hb.le hb'.le hi') hk.le))
  intro w hw
  exact lt_of_not_ge fun hu ↦ not_lt_of_ge (binary_error ht hh (hi _ hii) hk' hu) hw

theorem clock (hm : Coeff m s) (hs : 0 < s) (h : Rates m α r D)
    (ha : (∫ w, Real.log ‖m.A w‖ ∂p) < 0) :
    ∃ L : ℝ, 0 < L ∧ Slope m L (D/α) ∧ Predict m L := by
  obtain ⟨L,hL⟩ := slope hm hs h
  exact ⟨L,(neg_pos.mpr ha).trans_le (hL.lower hm hs),hL,predict hm hs h hL⟩

end Prediction

section Limits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    [Nontrivial E] {L c H τ : ℝ} {i : ℕ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    [Nontrivial E] in
lemma drift_limit {F : ℕ → ℝ} (h : ∀ k : ℕ, |F k - k*L| ≤ c) :
    Tendsto (fun k : ℕ ↦ F k / k) atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat c)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  rw [Real.norm_eq_abs,div_sub' hp.ne',abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  simpa [mul_comm] using h k

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [BorelSpace E] [Nontrivial E] in
lemma mean_gap (hm : Coeff m s) (hs : 0 < s) (h : Protected m α D) (hα : 0 < α)
    (hx : ‖x‖ = 1) :
    |(∫ w, Real.log ‖m.B w‖ ∂p) - mean m x| ≤ D/α := by
  let f (w : W) := Real.log ‖m.B w‖ - stretch m x w
  have hf := hm.mB.norm.log.sub (meas_stretch hm.mB x)
  have hn (w) : 0 ≤ f w := sub_nonneg.mpr (stretch_upper m hx _)
  have he (w) : f w ≤ loss (m.dual w) x^α / α :=
    (log_loss m hx w).le.trans (Real.log_le_rpow_div (loss_nn ..) hα)
  obtain ⟨hi,hb⟩ := h _ hx
  have hj : Integrable f p := (hi.div_const α).mono_nonneg hf.aestronglyMeasurable
    (ae_of_all _ hn) (ae_of_all _ he)
  have ht := int_stretch hm hs hx
  have hu : Integrable (fun w ↦ Real.log ‖m.B w‖) p := by
    simpa only [f,Pi.add_def,sub_add_cancel] using hj.add ht
  unfold mean
  rw [← integral_sub hu ht,abs_of_nonneg (integral_nonneg hn)]
  refine (integral_mono hj (hi.div_const α) he).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right hb hα.le

theorem Slope.limit (hL : Slope m L c) (hm : Coeff m s) (hs : 0 < s)
    (h : Rates m α r D) :
    Tendsto (fun k : ℕ ↦ (∫ w, Real.log ‖(word m k).B w‖ ∂words p k) / (k:ℝ))
      atTop (𝓝 L) := by
  obtain ⟨x⟩ : Nonempty (UnitProbe E) := have_probe
  apply drift_limit (c := D/α+c)
  intro k
  exact (abs_sub_le _ (mean (word m k) x.val) _).trans (add_le_add
    (mean_gap (word_coeff hm hs k) hs (h.loss k) h.pos x.property) (hL k _ x.property))

end Limits

end Tempo
end
