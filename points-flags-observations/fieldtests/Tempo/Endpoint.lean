import Tempo.Concatenation

/-! # A common test for the clock and the directions -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Tempo
open Paired Pullback Alignment
universe u

section Outer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ} {L τ H : ℝ}

theorem Predict.outer (h : Predict m L) (ht : 0 < τ) (hh : 0 < H) :
    ∃ (i₀ : ℕ) (K b : ℝ), 0 < K ∧ 0 < b ∧ b < 1 ∧
    ∀ i : ℕ, i₀ ≤ i → ∀ k j l : ℕ, i ≤ l+j+k → (↑(l+j+k) : ℝ) ≤ H*i →
      ((words p k).prod (words p l)).real
        {y | b^i < (words p j).real {w | (y,w) ∈ failed m L τ i k j l}} ≤ K*b^i := by
  obtain ⟨i₀,K,b,hK,hb,hb',hh⟩ := h τ H ht hh
  let u := Real.sqrt b
  have hu : 0 < u := Real.sqrt_pos.mpr hb
  have he : u^2 = b := Real.sq_sqrt hb.le
  refine ⟨i₀,K,u,hK,hu,by nlinarith,?_⟩
  intro i hi k j l hl hl'
  have h₀ := hh i hi (l+j+k) hl hl'
  rw [← failed_mass m L τ i k j l] at h₀
  apply le_of_mul_le_mul_left _ (pow_pos hu i)
  rw [show u^i*(K*u^i) = K*b^i by rw [← he,pow_right_comm u 2 i];ring]
  exact (thin (failed m L τ i k j l) (pow_pos hu i)).trans h₀

lemma units {y : ℝ} {j : ℤ} {t : ℝ}
    (hy : 0 < y) (h : |Real.log y/Real.log 2 - j| ≤ t) :
    2^j / (2:ℝ)^t ≤ y ∧ y ≤ 2^j * (2:ℝ)^t := by
  have hl := two_log
  obtain ⟨hu,hv⟩ := abs_le.mp h
  have h₁ : ((j : ℝ) - t) * Real.log 2 ≤ Real.log y :=
    (le_div_iff₀ hl).mp (by linarith)
  have h₂ : Real.log y ≤ (j + t : ℝ) * Real.log 2 :=
    (div_le_iff₀ hl).mp (by linarith)
  rw [← Real.log_le_log_iff (by positivity) hy,← Real.log_le_log_iff hy (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_zpow,Real.log_rpow (by norm_num)]
  exact ⟨by linarith,by linarith⟩

lemma good [Nontrivial E] {i k j l : ℕ} {v : Fin k → W} {u : Fin l → W} {w : Fin j → W}
    (h : ((v,u),w) ∉ failed m L τ i k j l) :
    2^(tick L (l+j+k)) / (2:ℝ)^(τ*i/2) ≤
      ‖((word m l).B u).comp (((word m j).B w).comp ((word m k).B v))‖ ∧
    ‖((word m l).B u).comp (((word m j).B w).comp ((word m k).B v))‖ ≤
      2^(tick L (l+j+k)) * (2:ℝ)^(τ*i/2) := by
  rw [← mix_inverse]
  exact units (inverse_positive _ _) (le_of_not_gt h)

end Outer

section Combined

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]

omit [IsProbabilityMeasure q] in
theorem synchronized {J : Type*} [Fintype J] [DecidableEq J] {e : Module.Basis J ℝ E}
    (base : Paired.Action q μ z n) (hf : full e q base.A)
    (hnf : ∀ c, ¬∀ᵐ w ∂q, base.A w c+base.trans w = c)
    (hz : Measurable z) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hd : 1 < Module.finrank ℝ E)
    (hm : Coeff m s) (hs : 0 < s)
    (ha : (∫ w, Real.log ‖m.A w‖ ∂p) < 0)
    {g : ℝ} (hg : 0 < g)
    (h : ∀ v : E, ‖v‖ = 1 → (∫ w, gain m v w ∂p) ≤ -g) :
    Control m ∧ Tags m (Module.finrank ℝ E) ∧ 
      ∃ α r D L, Rates m α r D ∧ 0 < L ∧ Slope m L (D/α) ∧ Predict m L ∧
      Tendsto (fun k : ℕ ↦ (∫ w, Real.log ‖(word m k).B w‖ ∂words p k) / (k:ℝ))
        atTop (𝓝 L) := by
  obtain ⟨hc,ht,α,r,D,hr⟩ := Alignment.observed base hf hnf hz hn hu hd hm hs ha hg h
  obtain ⟨L,hL,hl,hp⟩ := clock hm hs hr ha
  exact ⟨hc,ht,α,r,D,L,hr,hL,hl,hp,hl.limit hm hs hr⟩

end Combined

end Tempo
end
