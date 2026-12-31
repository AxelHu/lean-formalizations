import Masked.Accounts
import Masked.Tiers
import ObservationWindow

/-! # Exponential moments of exceptional positions and deterministic precision -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked

section Rare

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

namespace Scale
open scoped Classical
variable {A : Type*} {F : Set A}

def outside (F : Set A) (x : A) : ℕ := if x ∈ F then 0 else 1

def rare (F : Set A) (n : ℕ) (w : ℕ → A) := ∑ i : Fin n, outside F (w i)

theorem rare_le (F : Set A) (n : ℕ) (w : ℕ → A) : rare F n w ≤ n := by
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n))
    (fun i => outside F (w i)) 1 (by intro i _; by_cases e : w i ∈ F <;> simp [outside,e])
  simpa [rare] using h

theorem rare_next (F : Set A) (n : ℕ) (x : A) (w : ℕ → A) :
    rare F (n+1) (prepend x w) = outside F x + rare F n w := by
  unfold rare
  rw [Fin.sum_univ_succ]
  rfl

variable [MeasurableSpace A] (p : Measure A) [IsProbabilityMeasure p]

theorem measurable_outside (hF : MeasurableSet F) : Measurable (outside F) :=
  Measurable.ite hF measurable_const measurable_const

theorem measurable_rare (hF : MeasurableSet F) (n : ℕ) : Measurable (rare F n) :=
  Finset.measurable_fun_sum _ fun i _ => (measurable_outside hF).comp (measurable_pi_apply i.val)

theorem moment (hF : MeasurableSet F) (q : ℝ≥0∞) (n : ℕ) :
    ∫⁻ w, q ^ rare F n w ∂iid p = (∫⁻ x, q ^ outside F x ∂p) ^ n := by
  induction n with
  | zero => simp [rare]
  | succ n ih =>
    have hm : Measurable (fun w => q ^ rare F (n+1) w) :=
      (measurable_of_countable (fun r : ℕ => q^r)).comp (measurable_rare hF _)
    rw [← iid_prepend p,lintegral_map hm measurable_prepend,pow_succ',← ih]
    simp only [rare_next,pow_add]
    apply lintegral_prod_mul (f := fun x => q ^ outside F x) (g := fun w => q ^ rare F n w)
    · exact ((measurable_of_countable (fun r : ℕ => q^r)).comp (measurable_outside hF)).aemeasurable
    exact ((measurable_of_countable (fun r : ℕ => q^r)).comp (measurable_rare hF n)).aemeasurable

end Scale

end Rare

section Expected

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

namespace Scale
open scoped Classical
variable {A : Type*} [MeasurableSpace A] (p : Measure A) [IsProbabilityMeasure p] {F : Set A}

theorem single (hF : MeasurableSet F) (q : ℕ) :
    ∫⁻ x, (q:ℝ≥0∞) ^ outside F x ∂p = ENNReal.ofReal (p.real F + q * p.real Fᶜ) := by
  have e : (fun x => (q:ℝ≥0∞) ^ outside F x) =
      fun x => F.indicator (fun _ => (1:ℝ≥0∞)) x +
        Fᶜ.indicator (fun _ => (q:ℝ≥0∞)) x := by
    funext x
    by_cases hx : x ∈ F <;> simp [outside,hx]
  rw [e,lintegral_add_left (measurable_const.indicator hF),
    lintegral_indicator_const hF,lintegral_indicator_const hF.compl,one_mul,
    ENNReal.ofReal_add measureReal_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  simp [measureReal_def]

def average (p : Measure A) (F : Set A) (d q n : ℕ) : ℝ :=
  4 * (3+2*d+q) * q * ((n:ℝ)+1)^(d+1) * (p.real F + q * p.real Fᶜ)^n

theorem expected (hF : MeasurableSet F) (d q n : ℕ) :
    ∫⁻ w, (price d q n (rare F n w):ℝ≥0∞) ∂iid p = ENNReal.ofReal (average p F d q n) := by
  let K := 4 * (3+2*d+q) * q * (n+1)^(d+1)
  have e (r : ℕ) : (price d q n r:ℝ≥0∞) = K * (q:ℝ≥0∞)^r := by
    change ((K*q^r:ℕ):ℝ≥0∞) = _
    rw [Nat.cast_mul,Nat.cast_pow]
  simp only [e]
  rw [lintegral_const_mul' _ _ (by finiteness),moment p hF, single p hF]
  have h : 0 ≤ p.real F + q * p.real Fᶜ :=
    add_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  have hx : average p F d q n = (K:ℝ) * (p.real F + q * p.real Fᶜ)^n := by
    unfold average K
    push_cast
    rfl
  rw [hx, ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow h]

end Scale

end Expected

section Core

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

namespace Scale
open scoped Classical
variable {A : Type*} [MeasurableSpace A] (p : Measure A) [IsProbabilityMeasure p] {E F : Set A}

theorem small_core [MeasurableSingletonClass A]
    (hc : ∃ T : Set A, T.Countable ∧ ∀ᵐ a ∂p, a ∈ T)
    (hE : E.Finite) (q : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Set A, F.Finite ∧ E ⊆ F ∧ p.real F + q * p.real Fᶜ < exp ε := by
  obtain ⟨T,hT,_,_,ht⟩ := finite_atoms hc (ε / (q+1)) (by positivity)
  let S := E ∪ T
  refine ⟨S,hE.union hT,subset_union_left,lt_of_lt_of_le ?_ (add_one_le_exp _)⟩
  have h1 : p.real S ≤ 1 := by
    simpa using measureReal_mono (μ := p) (Set.subset_univ S)
  have h2 : p.real Sᶜ ≤ ε / (q+1) :=
    (measureReal_mono (compl_subset_compl.mpr (show T ⊆ S from subset_union_right))).trans ht
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q)
  have h4 : q * (ε / ((q:ℝ)+1)) < ε := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < (q:ℝ)+1)).mpr
    linarith
  linarith

omit [IsProbabilityMeasure p] in
theorem eventual_core (d q : ℕ) {ε : ℝ} (hf : p.real F + q * p.real Fᶜ < exp ε) :
    ∀ᶠ n : ℕ in atTop, average p F d q n ≤ exp (n * ε) := by
  let r := p.real F + q * p.real Fᶜ
  have hr : 0 ≤ r := add_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  have hp := exp_pos ε
  let C : ℝ := 4 * (3+2*d+q) * q
  have hc : 0 ≤ C := by unfold C; positivity
  have h := tendsto_pow_const_mul_const_pow_of_lt_one (d+1)
    (div_nonneg hr hp.le) ((div_lt_one hp).mpr hf)
  have h' := h.const_mul (C * 2^(d+1))
  rw [mul_zero] at h'
  filter_upwards [h'.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with n hn hn'
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1) (show (n:ℝ)+1 ≤ 2*n by linarith) (d+1)
  rw [mul_pow] at h2
  change C * ((n:ℝ)+1)^(d+1) * r^n ≤ _
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc) (pow_nonneg hr n)).trans
  rw [exp_nat_mul]
  change C * 2^(d+1) * ((n:ℝ)^(d+1) * (r/exp ε)^n) < 1 at hn
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_one (by positivity : 0 < exp ε ^ n)] at hn
  linarith only [hn]

end Scale

end Core

section Precision

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

namespace Scale
open scoped Classical
variable {A : Type*} [MeasurableSpace A] (p : Measure A) [IsProbabilityMeasure p] [MeasurableSingletonClass A] {E : Set A}

def Slow (l : ℕ → ℕ) : Prop :=
  Tendsto l atTop atTop ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (l n:ℝ) ≤ n * ε

theorem round (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, √(n:ℝ) ≤ n * (ε/2) ∧ (⌈(n:ℝ)*(ε/2)⌉₊:ℝ) ≤ n * ε := by
  have ht := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (2/ε)),
    ht.eventually (eventually_ge_atTop 1)] with n hn h1
  change 2/ε ≤ √(n:ℝ) at hn
  change 1 ≤ √(n:ℝ) at h1
  have hr : 2 ≤ √(n:ℝ) * ε := (div_le_iff₀ he).mp hn
  have hs := mul_le_mul_of_nonneg_left hr (sqrt_nonneg (n:ℝ))
  rw [← mul_assoc,← sq,Real.sq_sqrt (by positivity)] at hs
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)*(ε/2))
  constructor <;> linarith

/-- The precision is fixed before any code and any tests. The
degree bound for each finite core may grow arbitrarily fast. -/
theorem choose_length (hc : ∃ T : Set A, T.Countable ∧ ∀ᵐ a ∂p, a ∈ T)
    (hE : E.Finite) (d : Set A → ℕ) (q : ℕ) :
    ∃ l : ℕ → ℕ, Slow l ∧ ∀ n, ∃ F : Set A, F.Finite ∧ E ⊆ F ∧
      average p F (d F) q n ≤ exp (l n) := by
  let P := fun (n k : ℕ) => √(n:ℝ) ≤ k ∧
    ∃ F : Set A, F.Finite ∧ E ⊆ F ∧ average p F (d F) q n ≤ exp k
  have ex (n : ℕ) : ∃ k, P n k := by
    let x := max √(n:ℝ) (average p E (d E) q n)
    refine ⟨⌈x⌉₊,(le_max_left _ _).trans (Nat.le_ceil x),E,hE,Set.Subset.rfl,?_⟩
    exact ((le_max_right _ _).trans (Nat.le_ceil x)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  let l := fun n => Nat.find (ex n)
  have h (n) : P n (l n) := Nat.find_spec (ex n)
  refine ⟨l,⟨?_,?_⟩,fun n => (h n).2⟩
  · apply tendsto_atTop.2
    intro b
    have ht := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [ht.eventually (eventually_ge_atTop (b:ℝ))] with n hn
    exact_mod_cast (show (b:ℝ) ≤ (l n:ℝ) from hn.trans (h n).1)
  intro ε he
  obtain ⟨F,hF,hs,hg⟩ := small_core p hc hE q (half_pos he)
  filter_upwards [round ε he,eventual_core p (d F) q hg] with n hn hb
  apply le_trans _ hn.2
  apply Nat.cast_le.mpr
  exact Nat.find_min' (ex n) ⟨hn.1.trans (Nat.le_ceil _),F,hF,hs,hb.trans (exp_le_exp.mpr (Nat.le_ceil _))⟩

end Scale

end Precision

end LocalTest.Masked
end
