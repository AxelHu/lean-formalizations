import Tempo.Changes

/-! # A two-sided exponential estimate on words -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Tempo
open Paired Pullback Alignment
universe u

section Centre

variable {W : Type*} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {H : W → ℝ} {s R ε : ℝ}

/-- An integrable common exponential envelope controls both tails of a whole
family of centered increments. -/
theorem tilt (hs : 0 < s) (hH : ∀ w, 1 ≤ H w) (hi : Integrable (fun w ↦ H w^s) p)
    (hR : 0 ≤ R) (he : 0 < ε) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ r < 1 ∧
    ∀ f : W → ℝ, Integrable f p → (∫ w, f w ∂p) = 0 →
      (∀ w, |f w| ≤ Real.log (H w) + R) → ∀ c : ℝ, |c| ≤ 1 →
      Integrable (fun w ↦ Real.exp (a*(c*f w - ε))) p ∧
      (∫ w, Real.exp (a*(c*f w - ε)) ∂p) ≤ r := by
  let M := Real.exp (R+ε)
  have hp : 0 < M := Real.exp_pos _
  have hh : 1 ≤ M := Real.one_le_exp_iff.mpr (by positivity)
  have ht : Integrable (fun w ↦ (M*H w)^s) p := by
    have hn w := zero_le_one.trans (hH w)
    simp_rw [Real.mul_rpow hp.le (hn _)]
    exact hi.const_mul _
  obtain ⟨a,r,ha,_,_,hr,hr',h⟩ := common_power (H := fun w ↦ M*H w)
    (fun w ↦ one_le_mul_of_one_le_of_one_le hh (hH w)) hs ht he
  refine ⟨a,(1+r)/2,ha,by positivity,by linarith,?_⟩
  intro f hf h₀ hb c hc
  have hu (w) : |c*f w - ε| ≤ 4*Real.log (M*H w) := by
    have hn := Real.log_nonneg (hH w)
    rw [Real.log_mul hp.ne' (zero_lt_one.trans_le (hH w)).ne',
      show Real.log M = R+ε from Real.log_exp _]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_pos he]
    linarith [hb w,mul_le_of_le_one_left (abs_nonneg (f w)) hc]
  have hv : (∫ w, c*f w - ε ∂p) ≤ -ε := by
    rw [integral_sub (hf.const_mul c) (integrable_const _),integral_const_mul,
      h₀,mul_zero,integral_const,probReal_univ,one_smul,zero_sub]
  obtain ⟨hj,hj'⟩ := h _ hu hv
  exact ⟨hj,hj'.trans (by linarith)⟩

end Centre

section Steps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {c : ℝ}

def one (m : Paired.Action p μ z n) (k : ℕ) (x : E) (ε a c : ℝ) (w : W) :=
  Real.exp (a*(c*change m k x w - ε))

def Steps (m : Paired.Action p μ z n) (ε a r : ℝ) :=
  ∀ (k : ℕ) (x : E), ‖x‖ = 1 → ∀ c : ℝ, |c| ≤ 1 →
    Integrable (one m k x ε a c) p ∧ (∫ w, one m k x ε a c w ∂p) ≤ r

lemma steps (hm : Coeff m s) (hs : 0 < s) (h : Rates m α r D) (he : 0 < ε) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b < 1 ∧ Steps m ε a b := by
  have hu := h.pos
  have hd := h.finite
  have hp := price_pos m hs hu hd
  obtain ⟨a,b,ha,hb,hb',hh⟩ := tilt (H := size m) hs (fun _ ↦ amount_big ..)
    hm.moment (show 0 ≤ D/α+stepPrice m s α D by positivity) he
  refine ⟨a,b,ha,hb,hb',?_⟩
  intro k x hx
  obtain ⟨hi,hn,hc⟩ := change_data hm hs (h.loss k) h.pos hx
  exact hh _ hi hn (fun w ↦ (hc w).trans_eq (add_assoc ..))

def trialExp (m : Paired.Action p μ z n) (x : E) (k : ℕ) (ε a c : ℝ) (w : W) :=
  Real.exp (a*(c*(stretch m x w - mean m x) - k*ε))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [MeasurableSpace E] [BorelSpace E] in
lemma trial_meas (hm : Measurable m.B) (x : E) (k : ℕ) (ε a c : ℝ) :
    Measurable (trialExp m x k ε a c) := by
  have hi := meas_stretch hm x
  unfold trialExp
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma trial_next (m : Paired.Action p μ z n) (k : ℕ) (hx : ‖x‖ = 1) (ε a c : ℝ)
    (v : Fin k → W) (w : W) :
    trialExp (word m (k+1)) x (k+1) ε a c ((unlast W k).symm (v,w)) =
      trialExp (word m k) (after m w x) k ε a c v * one m k x ε a c w := by
  have he : stretch (word m (k+1)) x ((unlast W k).symm (v,w)) =
      stretch ((word m k).join m) x (v,w) := by
    rw [stretch,last_dual,MeasurableEquiv.apply_symm_apply]
    rfl
  unfold trialExp one change expected
  rw [he,stretch_join _ _ hx,← Real.exp_add,Nat.cast_succ]
  congr 1
  ring

end Steps

section Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {c : ℝ}

theorem Steps.word_exp (h : Steps m ε a r) (hr : 0 < r)
    (hm : Coeff m s) (hs : 0 < s) (hc : |c| ≤ 1) (k : ℕ) (hx : ‖x‖ = 1) :
    Integrable (trialExp (word m k) x k ε a c) (words p k) ∧
      (∫ w, trialExp (word m k) x k ε a c w ∂words p k) ≤ r^k := by
  induction k generalizing x with
  | zero =>
    letI := FiniteDimensional.complete ℝ E
    have he : ∀ w : Fin 0 → W, (word m 0).dual w = ContinuousLinearMap.id ℝ E :=
      fun _ ↦ ContinuousLinearMap.adjoint_id
    have hh : trialExp (word m 0) x 0 ε a c = fun _ ↦ 1 := by
      funext w
      simp [trialExp,mean,stretch,he,hx]
    rw [hh]
    simp
  | succ k ih =>
    let f := trialExp (word m (k+1)) x (k+1) ε a c
    let g := one m k x ε a c
    let e := unlast W k
    have he := unlast_law p k
    have hf : Measurable f := trial_meas (word_coeff hm hs (k+1)).mB _ _ _ _ _
    obtain ⟨hi,hb⟩ := h k x hx c hc
    have hu (w) : Integrable (fun v ↦ f (e.symm (v,w))) (words p k) ∧
        (∫ v, f (e.symm (v,w)) ∂words p k) ≤ r^k * g w := by
      have hw := ih (after_unit m hx w)
      have hh : (fun v ↦ f (e.symm (v,w))) =
          fun v ↦ trialExp (word m k) (after m w x) k ε a c v * g w :=
        funext fun v ↦ trial_next m k hx ε a c v w
      rw [hh]
      refine ⟨hw.1.mul_const _,?_⟩
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hw.2 (Real.exp_pos _).le
    obtain ⟨hj,hj'⟩ := Alignment.conditional (hf.comp e.symm.measurable)
      (fun _ ↦ (Real.exp_pos _).le) (hi.const_mul (r^k)) hu
    have hv : (f ∘ e.symm) ∘ e = f := funext fun w ↦ by simp
    have hk := he.integrable_comp_of_integrable hj
    rw [show (unlast W k) = e from rfl,hv] at hk
    refine ⟨hk,?_⟩
    change (∫ w, f w ∂words p (k+1)) ≤ _
    rw [← (MeasurePreserving.symm e he).integral_comp' f,pow_succ]
    refine hj'.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (by positivity)

end Laplace

section Tail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {c : ℝ}

omit [IsProbabilityMeasure p] in
lemma exp_measure {f : W → ℝ} (hn : ∀ w, 0 ≤ f w) (hi : Integrable f p)
    (hr : (∫ w, f w ∂p) ≤ r) :
    p.real {w | 1 ≤ f w} ≤ r := by
  have he := mul_meas_ge_le_integral_of_nonneg (ae_of_all p hn) hi 1
  rw [one_mul] at he
  exact he.trans hr

lemma Steps.one_tail (h : Steps m ε a r) (ha : 0 < a) (hr : 0 < r)
    (hm : Coeff m s) (hs : 0 < s) (hc : |c| ≤ 1) (k : ℕ) (hx : ‖x‖ = 1) :
    (words p k).real {w | k*ε ≤ c*(stretch (word m k) x w - mean (word m k) x)} ≤ r^k := by
  obtain ⟨hi,hb⟩ := h.word_exp hr hm hs hc k hx
  apply le_trans _ (exp_measure (fun _ ↦ (Real.exp_pos _).le) hi hb)
  exact measureReal_mono fun w hw ↦ Real.one_le_exp_iff.mpr (mul_nonneg ha.le (sub_nonneg.mpr hw))

theorem Steps.prescribed (h : Steps m ε a r) (ha : 0 < a) (hr : 0 < r)
    (hm : Coeff m s) (hs : 0 < s) (k : ℕ) (hx : ‖x‖ = 1) :
    (words p k).real {w | k*ε ≤ |stretch (word m k) x w - mean (word m k) x|} ≤
      2*r^k := by
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans
    (add_le_add (h.one_tail ha hr hm hs (c := 1) (by simp) k hx)
      (h.one_tail ha hr hm hs (c := -1) (by simp) k hx)))
  intro w hw
  simp only [mem_union,mem_setOf_eq,one_mul,neg_one_mul]
  simpa only [mem_setOf_eq,abs_eq_max_neg,le_max_iff] using hw

end Tail

end Tempo
end
