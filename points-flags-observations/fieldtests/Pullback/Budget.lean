import Pullback.Fields
import Pullback.Words

/-! # One exceptional set for all three first-block constraints -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Pullback
open Paired
universe u

section Truncation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {s r : ℝ}
    {F : Paired.Field E} {a b t C β : ℝ}

def bad (m : Paired.Action p μ z n) (F : Paired.Field E) (t a b : ℝ) :=
  {w | ‖m.B w (atPoint F (m.trans w))‖ ≤ t*‖m.B w‖*‖F‖ ∨
    a < ‖m.A w‖ ∨ b < ‖m.trans w‖}

lemma markov {f : W → ℝ} (hf : ∀ w, 0 ≤ f w) (hs : 0 < s) (ha : 0 < a)
    (hi : Integrable (fun w ↦ f w^s) p) (hr : (∫ w, f w^s ∂p) ≤ r) :
    p.real {w | a < f w} ≤ r/a^s := by
  apply markov_power hf hs ha hi
  rwa [mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha _).ne']

lemma bad_mass (hl : law.{u} μ z n β C) (hm : Coeff m s) (hz : Measurable z)
    (hs : 0 < s) (hu : s ≤ 1) (hr : (∫ w, ‖m.A w‖^s ∂p) ≤ r)
    (hr' : r ≤ 1/2) (hf : F ≠ 0) (ha : 0 < a) (ht : a ≤ t) (hb : 0 < b) :
    p.real (bad m F t a b) ≤ C*t^β + r/a^s + 2*(∫ x, weight z s x ∂μ)/b^s := by
  have hi : bad m F t a b ⊆
      ({w | ‖pull m w F‖ ≤ t * ‖m.B w‖ * ‖F‖} ∪ {w | a < ‖m.A w‖}) ∪
        {w | b < ‖m.trans w‖} := by
    rintro w (he | he | he)
    · rcases shift_inclusion m F t he with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (ht.trans_lt h))
    · exact Or.inl (Or.inr he)
    · exact Or.inr he
  refine (measureReal_mono hi).trans ((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add (hl W p m F hf t (ha.trans_le ht))
    (markov (fun w ↦ norm_nonneg (m.A w)) hs ha (hm.matrix hs) hr))) ?_))
  rw [two_mul]
  exact markov (fun w ↦ norm_nonneg (m.trans w)) hs hb (hm.shift hs)
    (hm.uniform_shift hs hu hz (hr.trans hr'))

theorem word_bad [Nontrivial E] (hl : law.{u} μ z n β C) (hm : Coeff m s)
    (hz : Measurable z) (hs : 0 < s) (hu : s ≤ 1)
    (hr : (∫ w, ‖m.A w‖^s ∂p) ≤ r) {k : ℕ} (hk : r^k ≤ 1/2)
    (hf : F ≠ 0) (ha : 0 < a) (ht : a ≤ t) (hb : 0 < b) :
    (words p k).real (bad (word m k) F t a b) ≤
        C*t^β + r^k/a^s + 2*(∫ x, weight z s x ∂μ)/b^s :=
  bad_mass hl (word_coeff hm hs k) hz hs hu (word_matrix hm hs hr k) hk hf ha ht hb

end Truncation

section Budget

variable {r a s t b C β I d : ℝ} {k i A : ℕ}

lemma multiplier (hr : r < 1) (ha : 0 < a) (s : ℝ) :
    ∃ A : ℕ, 0 < A ∧ r^A ≤ (1/2)*a^s := by
  obtain ⟨A,h⟩ := exists_pow_lt_of_lt_one (show 0 < min 1 ((1/2)*a^s) by positivity) hr
  exact ⟨A,Nat.pos_of_ne_zero (fun he ↦ by simpa [he] using (lt_min_iff.mp h).1),
    (lt_min_iff.mp h).2.le⟩

lemma matrix_budget (hr : 0 ≤ r) (hr' : r < 1) (ha : 0 < a)
    (ha' : a ≤ 1) (hs : 0 < s)
    (hA : r^A ≤ (1/2)*a^s) (hi : 0 < i) (hk : A*i ≤ k) :
    r^k ≤ 1/2 ∧ r^k / (a^i)^s ≤ (1/2)^i := by
  have hu := (pow_le_pow_of_le_one hr hr'.le hk).trans
    ((pow_mul r A i).le.trans (pow_le_pow_left₀ (by positivity) hA i))
  rw [mul_pow,Real.rpow_pow_comm ha.le] at hu
  refine ⟨hu.trans ?_,(div_le_iff₀ (by positivity)).mpr hu⟩
  have hc : (a^i)^s ≤ 1 := Real.rpow_le_one (by positivity)
    (pow_le_one₀ ha.le ha') hs.le
  exact (mul_le_of_le_one_right (by positivity) hc).trans
    (pow_le_of_le_one (by norm_num) (by norm_num) hi.ne')

def errorRatio (t b β s : ℝ) := max (max (t^β) (1/2)) (b^s)

lemma ratio_pos (ht : 0 < t) (b β s : ℝ) : 0 < errorRatio t b β s :=
  (Real.rpow_pos_of_pos ht _).trans_le ((le_max_left ..).trans (le_max_left ..))

lemma ratio_lt (ht : 0 < t) (ht' : t < 1) (hb : 0 < b) (hb' : b < 1)
    (hβ : 0 < β) (hs : 0 < s) : errorRatio t b β s < 1 :=
  max_lt (max_lt (Real.rpow_lt_one ht.le ht' hβ) (by norm_num))
    (Real.rpow_lt_one hb.le hb' hs)

lemma cost_budget (hc : 0 ≤ C) (hd : 0 < d) (ht : 0 < t) (hb : 0 < b) (hI : 0 ≤ I)
    (hr : r^k / (a^i)^s ≤ (1/2)^i) :
    C*(d*t^i)^β + r^k/(a^i)^s + 2*I/((b^i)⁻¹)^s ≤
      (C*d^β + 1 + 2*I)*(errorRatio t b β s)^i := by
  rw [add_mul,add_mul,one_mul,Real.mul_rpow hd.le (pow_nonneg ht.le i),
    ← Real.rpow_pow_comm ht.le,← mul_assoc,Real.inv_rpow (pow_nonneg hb.le i),
    div_inv_eq_mul,← Real.rpow_pow_comm hb.le]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((le_max_left ..).trans (le_max_left ..)) _) (by positivity))
    (hr.trans (pow_le_pow_left₀ (by norm_num)
      ((le_max_right ..).trans (le_max_left ..)) _)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (le_max_right ..) _) (by positivity))

end Budget

end Pullback
end
