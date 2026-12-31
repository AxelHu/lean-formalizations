import Paired.Direction

/-! # The joint power bound from a block test or from growth rates -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Endpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {z n : X → E}
    [FiniteDimensional ℝ E]
    {W : Type u} [MeasurableSpace W] {p : Measure W} {V : Type u} [MeasurableSpace V]
    {q : Measure V} [IsProbabilityMeasure p] [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {m : Action p μ z n} {s : ℝ} [Nontrivial E]
    {J : Type*} [Fintype J] [DecidableEq J] {e : Module.Basis J ℝ E}

/-- One fixed block. No prescribed rate of alignment of product directions,
no assumption on the tails of the stationary point and no affine density
theorem are needed. -/
theorem point_normal (base : Action q μ z n) (hf : full e q base.A)
    (hnf : ∀ c, ¬∀ᵐ w ∂q, base.A w c+base.trans w = c)
    (hz : Measurable z) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hd : 1 < Module.finrank ℝ E)
    (hm : Coeff m s) (hs : 0 < s)
    (ha : (∫ w, Real.log ‖m.A w‖ ∂p) < 0)
    {g : ℝ} (hg : 0 < g)
    (h : ∀ v : E, ‖v‖ = 1 → (∫ w, gain m v w ∂p) ≤ -g) :
    incidences μ z n := by
  let k := min (-(∫ w, Real.log ‖m.A w‖ ∂p)) g
  have hk : 0 < k := lt_min (neg_pos.mpr ha) hg
  have h₁ : (∫ w, Real.log ‖m.A w‖ ∂p) ≤ -k :=
    le_neg.mpr (min_le_left _ _)
  exact logarithmic base hf hnf hz hn hu hm hs hk h₁
    (area_test m hd hu hk fun v hv ↦ (h v hv).trans (neg_le_neg (min_le_right ..)))

omit [IsProbabilityMeasure p] in
/-- A form suited to the standard random product input.
Only one length satisfying the inequalities will actually be selected. -/
theorem from_growth {I : ℕ → Type u} [∀ i, MeasurableSpace (I i)]
    {b : ∀ i, Measure (I i)} [∀ i, IsProbabilityMeasure (b i)]
    (base : Action q μ z n) (hf : full e q base.A)
    (hnf : ∀ c, ¬∀ᵐ w ∂q, base.A w c+base.trans w = c)
    (hz : Measurable z) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hd : 1 < Module.finrank ℝ E)
    (M : ∀ i, Action (b i) μ z n)
    (hm : ∀ i, ∃ s : ℝ, 0 < s ∧ Coeff (M i) s)
    {top first second : ℝ} (ht : top < 0) (gap : second < first)
    (ha : Tendsto (fun i ↦ (∫ w, Real.log ‖(M i).A w‖ ∂b i)/(i:ℝ)) atTop (𝓝 top))
    (h₂ : Tendsto (fun i ↦ (∫ w, Real.log (spread ((M i).dual w)) ∂b i)/(i:ℝ))
      atTop (𝓝 (first+second)))
    (h₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ v : E, ‖v‖ = 1 →
      first-ε ≤ (∫ w, Real.log ‖(M i).dual w v‖ ∂b i)/(i:ℝ))
    (hfin : ∀ i, Integrable (fun w ↦ Real.log (spread ((M i).dual w))) (b i) ∧
      ∀ v : E, ‖v‖ = 1 → Integrable (fun w ↦ Real.log ‖(M i).dual w v‖) (b i)) :
    incidences μ z n := by
  let δ := (first-second)/4
  have hp : 0 < δ := div_pos (sub_pos.mpr gap) (by norm_num)
  have hh := (eventually_gt_atTop (0:ℕ)).and
    ((ha.eventually (gt_mem_nhds ht)).and
      ((h₂.eventually (gt_mem_nhds (lt_add_of_pos_right (first+second) hp))).and (h₁ δ hp)))
  obtain ⟨i,hi,hA,hB,hC⟩ := hh.exists
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  obtain ⟨t,hp',h₀⟩ := hm i
  have hl : (∫ w, Real.log ‖(M i).A w‖ ∂b i) < 0 := by
    simpa using (div_lt_iff₀ hi').mp hA
  refine point_normal base hf hnf hz hn hu hd h₀ hp' hl (mul_pos hp hi') ?_
  intro v hv
  have l := (le_div_iff₀ hi').mp (hC v hv)
  have u := (div_lt_iff₀ hi').mp hB
  unfold gain
  rw [integral_sub (hfin i).1 (((hfin i).2 v hv).const_mul 2),integral_const_mul]
  unfold δ at l u ⊢
  linarith

end Endpoint

end Paired
end
