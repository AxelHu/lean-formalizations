import Band.Frequency

/-! # Cosine and sine for the full middle law and most final words -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Band
open Paired Pullback Alignment Tempo
open scoped ComplexConjugate
universe u

section Size

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k j i : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {T : Endo E} {J C β u h η : ℝ}
    {ν : Measure E} [IsProbabilityMeasure ν]

def cost (m : Paired.Action p μ z n) (s : ℝ) := ∫ w, size m w^s ∂p

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma grows (m : Paired.Action p μ z n) (s : ℝ) : 0 ≤ cost m s :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (zero_le_one.trans (amount_big ..)) _

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma terminal_of_bound {w : W} (hb : size m w ≤ J) :
    Terminal (m.B w) J := by
  have hA : ‖m.A w‖ ≤ J := by
    unfold size amount at hb
    linarith [norm_nonneg (m.B w),norm_nonneg (m.trans w)]
  have hB : ‖m.B w‖ ≤ J := by
    unfold size amount at hb
    linarith [norm_nonneg (m.A w),norm_nonneg (m.trans w)]
  refine ⟨(amount_big ..).trans hb,fun x ↦ (m.B w).le_of_opNorm_le hB x,fun x ↦ ?_⟩
  exact (congrArg norm (m.left w x)).symm.le.trans ((m.A w).le_of_opNorm_le hA _)

lemma join_cost (hm : Coeff m s) (hl : Coeff l s) (hs : 0 < s) :
    cost (m.join l) s ≤ cost m s * cost l s := by
  unfold cost
  rw [← integral_prod_mul]
  refine integral_mono (hm.join hl hs).moment (hm.moment.mul_prod hl.moment) (fun w ↦ ?_)
  dsimp only
  have hn (v : W) : 0 ≤ size m v := zero_le_one.trans (amount_big ..)
  have hk (v : V) : 0 ≤ size l v := zero_le_one.trans (amount_big ..)
  rw [← Real.mul_rpow (hn _) (hk _)]
  exact Real.rpow_le_rpow (zero_le_one.trans (amount_big ..)) (joint_amount ..) hs.le

lemma word_cost [Nontrivial E] (hm : Coeff m s) (hs : 0 < s) (k : ℕ) :
    cost (word m k) s ≤ (cost m s)^k * (3:ℝ)^s := by
  induction k with
  | zero =>
    simp [cost,word,emptyAction,size,amount,ContinuousLinearMap.norm_id]
    norm_num
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    have hh := (splitLaw p k).integral_comp' (fun v ↦ size (m.join (word m k)) v^s)
    refine hh.le.trans ((join_cost hm (word_coeff hm hs k) hs).trans
      (mul_le_mul_of_nonneg_left ih (grows m s)))

end Size

section Windows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k j i : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {T : Endo E} {J C β u h η : ℝ}
    {ν : Measure E} [IsProbabilityMeasure ν]
variable [Nontrivial E] {F H d a' b M : ℝ} {L A l : ℕ}

lemma terminal_budget (hm : Coeff m s) (hs : 0 < s) (P : ℝ) (L : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ P ≤ H ∧ ∀ i k : ℕ, k ≤ L*i →
      (words p k).real {w | H^i < size (word m k) w} ≤ (3:ℝ)^s * (1/2)^i := by
  let a := max 1 (cost m s)
  let H := max (max 1 P) ((2*a^L)^(s⁻¹))
  have ha : 1 ≤ a := le_max_left ..
  have hp := zero_lt_one.trans_le ha
  have hH : 1 ≤ H := (le_max_left ..).trans (le_max_left ..)
  have h₀ := zero_lt_one.trans_le hH
  have hf : 2*a^L ≤ H^s := by
    rw [← Real.rpow_inv_rpow (by positivity : 0 ≤ 2*a^L) hs.ne']
    exact Real.rpow_le_rpow (by positivity) (le_max_right ..) hs.le
  refine ⟨H,hH,(le_max_right ..).trans (le_max_left ..),?_⟩
  intro i k hk
  have hu := pow_le_pow_left₀ (grows m s) (show cost m s ≤ a from le_max_right ..) k
  have hv := hu.trans (pow_le_pow_right₀ ha hk)
  have he : (cost m s)^k ≤ (1/2:ℝ)^i * (H^i)^s := by
    rw [← Real.rpow_pow_comm h₀.le,← mul_pow]
    apply hv.trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hf]) i
  refine (Pullback.markov (fun _ ↦ zero_le_one.trans (amount_big ..)) hs
      (pow_pos h₀ i) (word_coeff hm hs k).moment (word_cost hm hs k)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (3:ℝ)^s)).trans_eq (by ring)

end Windows

section RealModes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k j i : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {T : Endo E} {J C β u h η : ℝ}
    {ν : Measure E} [IsProbabilityMeasure ν]
variable [Nontrivial E] {F P H d a' b M : ℝ} {L A l : ℕ}

def lengthLog (m : Paired.Action p μ z n) (T : Endo E) (x : E) (w : W) :=
  Real.log ‖T (m.B w x)‖

def Whole (m : Paired.Action p μ z n) (T : Endo E) (F P d : ℝ) :=
  ∀ x : E, x ≠ 0 → ∀ t : ℝ, F ≤ |t| → |t| ≤ P →
  |∫ w, Real.cos (t * lengthLog m T x w) ∂p| +
  |∫ w, Real.sin (t * lengthLog m T x w) ∂p| ≤ d

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [Nontrivial E] in
theorem length_meas (hm : Measurable m.B) (T : Endo E) (x : E) :
    Measurable (lengthLog m T x) := by
  have hh := (image_meas hm).comp
    (show Measurable (fun w : W ↦ (w,x)) from measurable_id.prodMk measurable_const)
  exact (T.continuous.measurable.comp hh).norm.log

omit [IsProbabilityMeasure μ] [Nontrivial E] in
lemma whole_of_sample (hm : Measurable m.B)
    (hh : ∀ t : ℝ, F ≤ |t| → |t| ≤ P → ∀ x : E, x ≠ 0 → ‖sample m T t x‖ ≤ d) :
    Whole m T F P (2*d) := by
  intro x hx t hf hp
  exact (wave_average (length_meas hm T x) t).trans
    (mul_le_mul_of_nonneg_left (hh _ hf hp _ hx) two_pos.le)

lemma precision (hP : 1 ≤ P) (hi : 0 < i) {N : ℕ} (hn : 0 < N) (hu : (N:ℝ) ≤ P^i) :
    2*((1/4:ℝ)/P)^i ≤ 1/(2*N:ℝ) := by
  have hp := zero_lt_one.trans_le hP
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hv := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num) hi
  rw [pow_one] at hv
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv two_pos.le)
    (show 0 ≤ (2:ℝ)*N by positivity)).trans (by linarith only [hu])

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma Whole.restrict (hh : Whole m T F P d)
    {U c : ℝ} (hU : U ≤ P) (hd : d ≤ c) : Whole m T F U c :=
  fun x hx t ht hu ↦ (hh x hx t ht (hu.trans hU)).trans hd

end RealModes

section Ends

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k j i : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {T : Endo E} {J C β u h η : ℝ}
    {ν : Measure E} [IsProbabilityMeasure ν]
variable [Nontrivial E] {F P H d a' b M : ℝ} {L A l : ℕ}

/-- The final word is read first. The whole middle law is then used for the
cosine and sine estimate, at every input and every frequency in the band. -/
def Ends (m : Paired.Action p μ z n) (F P : ℝ) :=
  ∀ L : ℕ, ∃ (A : ℕ) (H C : ℝ), 0 < A ∧ 1 ≤ H ∧ 0 < C ∧
  ∀ᶠ i : ℕ in atTop, ∀ k : ℕ, k ≤ L*i →
    (words p k).real {w | H^i < size (word m k) w} ≤ C*(1/2)^i ∧
    ∀ w, size (word m k) w ≤ H^i → ∀ j : ℕ, A*i ≤ j →
      ∀ N : ℕ, 0 < N → (N:ℝ) ≤ P^i →
        Whole (word m j) ((word m k).B w) (F^i) N (1/(2*N:ℝ))

theorem ends (hm : Coeff m s) (hs : 0 < s) (hv : Rates m α r D)
    (hc : Control m) (hν : Invariant m ν) (hP : 1 ≤ P)
    (hi : Input m ν F P) : Ends m F P := by
  intro L
  obtain ⟨H,hH,hHP,hb⟩ := terminal_budget hm hs P L
  have hp := zero_lt_one.trans_le hP
  let d := (1/4:ℝ)/P
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < 1 := (div_lt_one hp).mpr (by linarith)
  obtain ⟨A,hA,ha⟩ := control_decay hm hs hv hc hν hH hp.le hHP hi hd hd'
  refine ⟨A,H,(3:ℝ)^s,hA,hH,by positivity,?_⟩
  filter_upwards [ha,eventually_gt_atTop (0:ℕ)] with i hlarge hi
  intro k hk
  refine ⟨hb i k hk,?_⟩
  intro w hw j hj N hn hu
  exact (whole_of_sample (word_coeff hm hs j).mB
    (hlarge j hj _ (terminal_of_bound hw))).restrict hu (precision hP hi hn hu)

end Ends

end Band
end
