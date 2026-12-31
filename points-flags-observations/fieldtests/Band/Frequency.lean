import Band.Iteration

/-! # Arbitrary exponential precision on a prescribed band -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Band
open Paired Pullback Alignment Tempo
open scoped ComplexConjugate
universe u

section Finite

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
variable [Nontrivial E]

theorem finite (hm : Coeff m s) (hs : 0 < s) (hT : Terminal T J)
    (hl : law.{u} μ z n β C) (hC : 0 < C)
    (hν : Invariant m ν) (he : 0 < η) (hh : 0 < h) (hD : 0 ≤ D)
    (hd : Synced (word m k) h D)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hp : Pair (word m k) ν t r)
    (M : ℕ) (hj : (k+k)*M ≤ j) (hx : x ≠ 0) :
    ‖sample (word m j) T t x‖ ≤ r^M + 4*(modulus t J h η C β + 2*D) :=
  iter hm hs hT hν.nonzero (hν.all hm hs k).push (mod_nn hC he hh _ _ _) hD hd
    (fun j ↦ sample_smooth (word_coeff hm hs j).mB hl he hh hT _) hr hr' hp M hj hx

def Input (m : Paired.Action p μ z n) (ν : Measure E) (F H : ℝ) :=
  ∀ A : ℕ, ∃ (L : ℕ) (b : ℝ), A ≤ L ∧ 0 < b ∧ b < 1 ∧
    ∀ᶠ i : ℕ in atTop, ∀ t : ℝ, F^i ≤ |t| → |t| ≤ H^i → Pair (word m (L*i)) ν t (b^i)

/-- One fixed linear length multiplier works uniformly over the whole band
and over every admissible last block, even if that block varies with i. -/
def Decay (m : Paired.Action p μ z n) (F P H d : ℝ) :=
  ∃ A : ℕ, 0 < A ∧ ∀ᶠ i : ℕ in atTop,
    ∀ j : ℕ, A*i ≤ j → ∀ (T : Endo E), Terminal T (H^i) →
      ∀ t : ℝ, F^i ≤ |t| → |t| ≤ P^i → ∀ x : E, x ≠ 0 →
        ‖sample (word m j) T t x‖ ≤ d^i

end Finite

section Scales

variable {C β H b d a t η K : ℝ} {i : ℕ}

def needle (d β : ℝ) := d^(β⁻¹)

def meshSize (d β H : ℝ) := d*needle d β / H^3

lemma needle_pos (hd : 0 < d) (β : ℝ) : 0 < needle d β := Real.rpow_pos_of_pos hd _

lemma mesh_pos (hd : 0 < d) (hH : 1 ≤ H) (β : ℝ) : 0 < meshSize d β H :=
  div_pos (mul_pos hd (needle_pos hd β)) (pow_pos (zero_lt_one.trans_le hH) _)

lemma mesh_small (hd : 0 < d) (hd' : d < 1) (hβ : 0 < β) (hH : 1 ≤ H) :
    meshSize d β H < 1 := by
  have hn : needle d β ≤ 1 := Real.rpow_le_one hd.le hd'.le (inv_nonneg.mpr hβ.le)
  exact (div_le_self (mul_nonneg hd.le (needle_pos hd _).le) (one_le_pow₀ hH)).trans_lt
    ((mul_le_of_le_one_right hd.le hn).trans_lt hd')

lemma precise (hd : 0 < d) (hβ : 0 < β) (hH : 1 ≤ H)
    (ht : |t| ≤ H^i) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 2*(meshSize d β H)^i) :
    modulus t (H^i) h ((needle d β)^i) C β ≤ (4+4*C)*d^i := by
  let u := needle d β
  have hu : 0 < u := needle_pos hd β
  have hp := zero_lt_one.trans_le hH
  have ha : (u^i)^β = d^i := by
    rw [← Real.rpow_pow_comm hu.le]
    exact congrArg (fun x : ℝ ↦ x^i) (Real.rpow_inv_rpow hd.le hβ.ne')
  have hb : (H^i)^3 * h ≤ 2*d^i*u^i := by
    apply (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ (H^i)^3)).trans_eq
    rw [meshSize,div_pow,mul_pow,pow_right_comm H i 3]
    unfold u
    field_simp
  have hc : 2 * |t| * ((H^i)^2*h/u^i) ≤ 4*d^i := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht two_pos.le)
      (by positivity : 0 ≤ (H^i)^2*h/u^i)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hb]
  unfold modulus
  change 2 * |t| * ((H^i)^2*h/u^i) + 2*(C*(u^i)^β+C*(u^i)^β) ≤ _
  rw [ha]
  linarith

lemma absorb (ha : 0 < a) (had : a < d) (K : ℝ) :
    ∀ᶠ i : ℕ in atTop, K*a^i ≤ d^i := by
  have hd := ha.trans had
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_pos ha hd).le ((div_lt_one hd).mpr had)).const_mul K
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_le_const zero_lt_one] with i hi
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at hi
  exact hi

lemma repeat_small (hb' : b < 1) (ha : 0 < a) (ha' : a < 1) :
    ∃ M : ℕ, 0 < M ∧ b^M ≤ a := by
  obtain ⟨M,hM⟩ := exists_pow_lt_of_lt_one ha hb'
  refine ⟨M,Nat.pos_of_ne_zero ?_,hM.le⟩
  rintro rfl
  exact not_lt_of_ge ha'.le (by simpa using hM)

end Scales

section Rays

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

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
/-- Synchronization at a prescribed small price. The exponent used in
the direction estimate can be a larger fixed multiple of the scale. -/
lemma directions (hm : Rates m α r D) (hl : law.{u} μ z n β C)
    (hc : 0 < C) (hβ : 0 < β) (hd : 0 < d) (hd' : d < 1) (hH : 1 ≤ H) :
    ∃ (A : ℕ) (M : ℝ), 0 < A ∧ 0 < M ∧
    ∀ i k : ℕ, A*i ≤ k →
      Synced (word m k) (2*(meshSize d β H)^i) (M*d^i) := by
  have hu := mesh_pos hd hH β
  have hv := mesh_small hd hd' hβ hH
  obtain ⟨L,M,b,hb⟩ := hm.estimates hl hβ hc hu hv
  obtain ⟨l,hh,he⟩ := repeat_small hb.decay hd hd'
  refine ⟨L*l,M,Nat.mul_pos hb.mult hh,hb.pos,?_⟩
  intro i k hk x y hx hy
  rw [Nat.mul_assoc] at hk
  have hi := Nat.le_mul_of_pos_left i hh
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.le hv.le hi) two_pos.le
  refine (measureReal_mono (fun w hw ↦ lt_of_le_of_lt h₁ hw)).trans
    ((hb.couple _ _ hk x y hx hy).trans ?_)
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_pos hb.rate _).le he i) hb.pos.le

end Rays

section Decay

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

theorem decay (hm : Coeff m s) (hs : 0 < s) (hv : Rates m α r D)
    (hl : law.{u} μ z n β C) (hc : 0 < C) (hβ : 0 < β)
    (hν : Invariant m ν) (hH : 1 ≤ H) (hP : 0 ≤ P) (hpH : P ≤ H) (hi : Input m ν F P) (hd : 0 < d) (hd' : d < 1) :
    Decay m F P H d := by
  let a := d/2
  have ha : 0 < a := half_pos hd
  have had : a < d := half_lt_self hd
  have ha' := had.trans hd'
  obtain ⟨A,M,hA,hM,hg⟩ := directions hv hl hc hβ ha ha' hH
  obtain ⟨L,b,hL,hb,hb',hp⟩ := hi A
  obtain ⟨m₀,hm₀,hsmall⟩ := repeat_small hb' ha ha'
  let c := 1+4*(4+4*C+2*M)
  have hw := mesh_pos ha hH β
  have hL' := hA.trans_le hL
  have hf := (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb').eventually_le_const
    (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨(L+L)*m₀,by positivity,?_⟩
  filter_upwards [hp,hf,absorb ha had c] with i hpair hhalf hcap
  intro j hj T hT t ht ht' x hx
  have hh : (L*i + L*i)*m₀ ≤ j := by rw [← add_mul,mul_right_comm]; exact hj
  have hdir := hg i (L*i) (Nat.mul_le_mul_right i hL)
  have hmes : 0 < 2*meshSize a β H^i := by positivity
  apply (finite hm hs hT hl hc hν (pow_pos (needle_pos ha β) i) hmes
    (by positivity) hdir (pow_pos hb i).le hhalf (hpair t ht ht') m₀ hh hx).trans
  rw [pow_right_comm b i m₀]
  have hpow := pow_le_pow_left₀ (pow_pos hb _).le hsmall i
  have hpr := precise ha hβ hH (ht'.trans (pow_le_pow_left₀ hP hpH i)) hmes le_rfl (C := C)
  unfold c at hcap
  linarith only [hcap,hpr,hpow]

theorem control_decay (hm : Coeff m s) (hs : 0 < s) (hv : Rates m α r D)
    (hc : Control m) (hν : Invariant m ν) (hH : 1 ≤ H) (hP : 0 ≤ P) (hpH : P ≤ H)
    (hi : Input m ν F P) (hd : 0 < d) (hd' : d < 1) :
    Decay m F P H d := by
  obtain ⟨β,C,hβ,hc,hl⟩ := hc.vectors
  exact decay hm hs hv hl hc hβ hν hH hP hpH hi hd hd'

end Decay

end Band
end
