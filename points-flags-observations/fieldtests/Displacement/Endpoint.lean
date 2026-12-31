import Displacement.Budgets

/-! # One experiment from the affine hypotheses -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Displacement
open Paired Pullback Alignment Tempo Band
universe u

section Program

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z n : Ω → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {m : Paired.Action p μ z n}
    {V : Type u} [MeasurableSpace V] {q : Measure V} [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n}
    {F : Paired.Field E} {e y : E} {w : W} {v : V}
    {X Y B J N Δ Q : ℝ}
    {Z : Type u} [MeasurableSpace Z] {r : Measure Z} [IsProbabilityMeasure r]
    {o : Paired.Action r μ z n} {x : Ω} {a : Z} {t θ c d h : ℝ}
    {i k j L A : ℕ} {D : ℕ} {s τ K drift : ℝ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    [Nontrivial E]

def Program (m : Paired.Action p μ z n) (D : ℕ) (drift τ B : ℝ) :=
  ∃ (k j L : ℕ) (K c b : ℝ), 0 < k ∧ 0 < j ∧ 0 < L ∧ 0 < K ∧ 0 < c ∧ 0 < b ∧ b < 1 ∧
    ∀ᶠ i : ℕ in atTop, ∀ N : ℕ, 0 < N → 16*((2:ℝ)^τ)^i*N ≤ (2:ℝ)^i →
      Tests (word m (k*i)) (word m (j*i)) (word m (L*i)) D (predicted drift k j L i)
        (((2:ℝ)^τ)^i) ((2:ℝ)^i) B N K c (b^i)

theorem program (hc : Control m) (hg : Tags m D) (hp : Predict m drift)
    (hu : Ends m ((2:ℝ)^τ) 2) (hz : Measurable z) (hm : Coeff m s) (hs : 0 < s)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hB : 1 ≤ B) : Program m D drift τ B := by
  obtain ⟨L,K,c,hL,hK,hc',hi⟩ := pictures hg
  obtain ⟨j,hj,hj'⟩ := modes hu L
  obtain ⟨k,hk,hk'⟩ := launch hc ht ht' hB
  have h₀ := scheduled hp ht hk j L
  have h₁ := tail hc hz ht
  obtain ⟨b,hb,hb',h⟩ := (hi.and (hj'.and (hk'.and (h₀.and h₁)))).assign
  have hh := tendsto_pow_atTop_atTop_of_one_lt (base_large ht)
  refine ⟨k,j,L,K,c,b,hk,hj,hL,hK,hc',hb,hb',?_⟩
  filter_upwards [h,hh.eventually (eventually_ge_atTop 2),hh.eventually (eventually_ge_atTop B)]
    with i H hy hy'
  obtain ⟨ha,ho,hv,hw,htm,hz'⟩ := H
  intro N hn hn'
  have hr : Scale (((2:ℝ)^τ)^i) ((base τ)^i) B ((2:ℝ)^i) N :=
    ⟨hy,base_four τ i,hB,hy',by exact_mod_cast hn,hn'⟩
  have hn'' : (N:ℝ) ≤ (2:ℝ)^i := by
    apply le_trans _ hn'
    exact le_mul_of_one_le_left (by positivity) (by linarith [hr.x_one])
  exact tests ha hr (predicted_pos ..) (htm _ le_rfl) hz' (hw _ _ _ le_rfl)
    (hv _ le_rfl N hn hn'') (word_coeff hm hs _).mB (word_coeff hm hs _).mB ho

end Program

section Conclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z n : Ω → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {m : Paired.Action p μ z n}
    {V : Type u} [MeasurableSpace V] {q : Measure V} [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n}
    {F : Paired.Field E} {e y : E} {w : W} {v : V}
    {X Y B J N Δ Q : ℝ}
    {Z : Type u} [MeasurableSpace Z] {r : Measure Z} [IsProbabilityMeasure r]
    {o : Paired.Action r μ z n} {x : Ω} {a : Z} {t θ c d h : ℝ}
    {i k j L A : ℕ} {D : ℕ} {s τ K drift : ℝ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    [Nontrivial E]
    {ν : Measure E} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure q] in
/-- The test family uses the original product law on each of the three
pieces. The reference law for affine nonconcentration need not be the
test block. The hypotheses on the inverse stationary direction are
explicit. -/
theorem displacement {I : Type*} [Fintype I] [DecidableEq I] {u : Module.Basis I ℝ E}
    (source : Paired.Action q μ z n) (hf : full u q source.A)
    (hnf : ∀ c, ¬∀ᵐ w ∂q, source.A w c+source.trans w = c)
    (hz : Measurable z) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hd : 1 < Module.finrank ℝ E)
    (hm : Coeff m s) (hs : 0 < s)
    (ha : (∫ w, Real.log ‖m.A w‖ ∂p) < 0)
    {g : ℝ} (hg : 0 < g)
    (h : ∀ v : E, ‖v‖ = 1 → (∫ w, gain m v w ∂p) ≤ -g)
    (hν : Invariant m ν) :
    ∃ drift : ℝ, 0 < drift ∧
      Tendsto (fun k : ℕ ↦ (∫ w, Real.log ‖(word m k).B w‖ ∂words p k) / (k:ℝ))
        atTop (𝓝 drift) ∧
      ∀ τ B : ℝ, 0 < τ → τ ≤ 1 → 1 ≤ B → Ratios ν ((2:ℝ)^τ) 2 →
        Program m (Module.finrank ℝ E) drift τ B := by
  obtain ⟨hc,ht,_,_,_,drift,hr,hl,_,hp,hl'⟩ :=
    synchronized source hf hnf hz hn hu hd hm hs ha hg h
  refine ⟨drift,hl,hl',?_⟩
  intro τ B ht₀ ht₁ hB hF
  exact program hc ht hp (whole_band hm hs hr hc hd hν one_le_two hF) hz hm hs ht₀ ht₁ hB

end Conclusion

end Displacement
end
