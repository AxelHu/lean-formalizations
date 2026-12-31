import Pullback.Budget

/-! # Uniform first-block escape from a finite mean test -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Pullback
open Paired
universe u

section Escape

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {s r : ℝ}
    {F : Paired.Field E} {a b t C β : ℝ} {d : ℝ} [Nontrivial E]

/-- The same exponent and prefactor apply for arbitrarily long words.
Here b is the reciprocal of the growth base allowed for translations. -/
def Escape (m : Paired.Action p μ z n) (t a b d : ℝ) :=
  ∃ (A : ℕ) (C ρ : ℝ), 0 < A ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ i : ℕ, 0 < i → ∀ k : ℕ, A*i ≤ k → ∀ F : Paired.Field E, F ≠ 0 →
      (words p k).real (bad (word m k) F (d*t^i) (a^i) ((b^i)⁻¹)) ≤ C*ρ^i

theorem escape (hl : law.{u} μ z n β C) (hc : 0 < C) (hβ : 0 < β)
    (hm : Coeff m s) (hz : Measurable z) (hs : 0 < s) (hu : s ≤ 1)
    (hr : 0 ≤ r) (hr' : r < 1) (he : (∫ w, ‖m.A w‖^s ∂p) ≤ r)
    (ha : 0 < a) (hat : a ≤ t) (ht : t < 1) (hb : 0 < b) (hb' : b < 1)
    (hd : 1 ≤ d) : Escape m t a b d := by
  let I := ∫ x, weight z s x ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have ht₀ := ha.trans_le hat
  have hd₀ := zero_lt_one.trans_le hd
  obtain ⟨A,hA,h⟩ := multiplier hr' ha s
  refine ⟨A,C*d^β+1+2*I,errorRatio t b β s,hA,by positivity,ratio_pos ht₀ _ _ _,
    ratio_lt ht₀ ht hb hb' hβ hs,?_⟩
  intro i hi k hk F hf
  have hg := matrix_budget hr hr' ha (hat.trans ht.le) hs h hi hk
  have hle : a^i ≤ d*t^i := (pow_le_pow_left₀ ha.le hat i).trans
    (le_mul_of_one_le_left (by positivity) hd)
  exact (word_bad hl hm hz hs hu he hg.1 hf (pow_pos ha i) hle (by positivity)).trans
    (cost_budget hc.le hd₀ ht₀ hb hI hg.2)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)]
    [BorelSpace (Endo E)] [Nontrivial E] in
lemma absolute {k i : ℕ}
    (hF : (t^i)^2 ≤ (d*t^i)*‖F‖) {w : Fin k → W}
    (h : w ∉ bad (word m k) F (d*t^i) (a^i) ((b^i)⁻¹)) :
    (t^i)^2 * ‖(word m k).B w‖ < ‖(word m k).B w (atPoint F ((word m k).trans w))‖ ∧
      ‖(word m k).A w‖ ≤ a^i ∧ ‖(word m k).trans w‖ ≤ (b^i)⁻¹ := by
  simp only [bad,Set.mem_setOf_eq,not_or,not_le,not_lt] at h
  exact ⟨(mul_le_mul_of_nonneg_right hF (norm_nonneg _)).trans_lt
    (by rw [mul_right_comm];exact h.1),h.2⟩

end Escape

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {s r : ℝ}
    {F : Paired.Field E} {a b t C β : ℝ} [Nontrivial E]

structure Control (m : Paired.Action p μ z n) : Prop where
  vectors : ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ law.{u} μ z n β C
  tail : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ Integrable (weight z s) μ
  blocks : ∀ t a b d : ℝ, 0 < a → a ≤ t → t < 1 → 0 < b → b < 1 → 1 ≤ d →
    Escape m t a b d

theorem from_incidence (hz : Measurable z) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hi : incidences μ z n)
    (hm : Coeff m s) (hs : 0 < s) (ha : (∫ w, Real.log ‖m.A w‖ ∂p) < 0) :
    Control m := by
  obtain ⟨β,K,hβ,hk,h⟩ := hi
  obtain ⟨C,hc,hl⟩ := pull_law.{u} hz hn hu h hβ hk
  obtain ⟨a,r,h₀,h₁,_,hr,hr',hc',he⟩ := matrix_power hm hs ha
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < (1:ℝ)/2 by norm_num) hr'
  exact ⟨⟨β,C,hβ,hc,hl⟩,
    ⟨a,h₀,h₁,(word_coeff hc' h₀ k).stationary h₀ h₁ hz
      ((word_matrix hc' h₀ he k).trans hk.le)⟩,
    fun _ _ _ _ ↦ escape hl hc hβ hc' hz h₀ h₁ hr.le hr' he⟩

omit [IsProbabilityMeasure q] in
theorem criterion {J : Type*} [Fintype J] [DecidableEq J] {e : Module.Basis J ℝ E}
    (base : Paired.Action q μ z n) (hf : full e q base.A)
    (hnf : ∀ c, ¬∀ᵐ w ∂q, base.A w c+base.trans w = c)
    (hz : Measurable z) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hd : 1 < Module.finrank ℝ E)
    (hm : Coeff m s) (hs : 0 < s)
    (ha : (∫ w, Real.log ‖m.A w‖ ∂p) < 0)
    {g : ℝ} (hg : 0 < g)
    (h : ∀ v : E, ‖v‖ = 1 → (∫ w, gain m v w ∂p) ≤ -g) :
    Control m :=
  from_incidence hz hn hu (point_normal base hf hnf hz hn hu hd hm hs ha hg h) hm hs ha

end Criterion

end Pullback
end
