import MeshCounts.Transport

/-! # Uniform estimates over lists of different countable alphabets -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace MeshCounts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular
open Forecasts

section Costs

variable {Ω Y A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [MeasurableSpace A]
    {v : Ω → Y} {u' : Ω → ℕ → A} {B : Set Ω} {c : ℝ}
    {f : (ℕ → Measure Ω) → Ω → ℝ}

/-- Only deterministic count statements go into the menu. The
alphabet of a report can vary between entries. -/
inductive Counted (v : Ω → Y) (u' : Ω → ℕ → A) (B : Set Ω) (c : ℝ) :
    ((ℕ → Measure Ω) → Ω → ℝ) → Prop where
  | ordinary {U : Type u} [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
      {Q : Ω → U} {i : ℕ}
      (hq : Measurable Q) (h : One B (before v u' i) Q c) :
      Counted v u' B c (fun b x ↦ loss (b i) Q x)
  | relative {U V : Type u} [MeasurableSpace U] [MeasurableSpace V]
      [MeasurableSingletonClass U] [MeasurableSingletonClass V] [Countable U] [Countable V]
      {Q : Ω → U} {R : Ω → V} {i : ℕ}
      (hr : Measurable R) (hq : Measurable Q) (h : On B (before v u' i) R Q c) :
      Counted v u' B c (fun b x ↦ extra (b i) R Q x)

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y] [StandardBorelSpace A]

theorem Counted.spent (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (hu : Measurable u') (hB : MeasurableSet B) (h : Counted v u' B c f) (t : ℝ) :
    μ {x | x ∈ B ∧ ¬f (beliefs μ v u' x) x ≤ c+t} ≤ mass (-t) := by
  cases h with
  | ordinary hq h => exact one μ (before_m hv hu _) hB hq h t
  | relative hr hq h => exact bound μ (before_m hv hu _) hB hr hq h t

structure Item (v : Ω → Y) (u' : Ω → ℕ → A) where
  retained : Set Ω
  measurable : MeasurableSet retained
  cap : ℝ
  cost : (ℕ → Measure Ω) → Ω → ℝ
  witness : Counted.{u, _, _, _} v u' retained cap cost

end Costs

section Together

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ → ℕ}

theorem together (μ : Measure Ω)
    (P : ∀ n, Fin (N n) → ℝ → Ω → Prop)
    (h : ∀ n i t, μ {x | ¬P n i t x} ≤ 4 * mass (-t)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ i, P n i (priceAt n (N n)) x := by
  have h₁ (n : ℕ) (t : ℝ) :
      μ {x | ¬∀ i, P n i t x} ≤ (N n:ℝ≥0∞)*(4 * mass (-t)) := by
    rw [show {x | ¬∀ i, P n i t x} = ⋃ i, {x | ¬P n i t x} by ext; simp]
    apply (measure_iUnion_fintype_le μ _).trans
    exact (Finset.sum_le_sum fun i _ ↦ h n i t).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])
  have h₂ := ae_eventually_notMem (ne_top_of_le_ne_top (test_summable N)
    (ENNReal.tsum_le_tsum fun n ↦ h₁ n (priceAt n (N n))))
  simpa only [mem_setOf_eq,not_not] using h₂

end Together

section Menu

variable {Ω Y A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [MeasurableSpace A]
    {v : Ω → Y} {u' : Ω → ℕ → A} {B : Set Ω} {c : ℝ}
    {f : (ℕ → Measure Ω) → Ω → ℝ}
variable {l : ℕ} {I : Fin l → Item.{u, _, _, _} v u'} {x : Ω} {t : ℝ}
    {b : ℕ → Measure Ω} {H : ℕ → ℕ}

def Matched (I : Fin l → Item.{u, _, _, _} v u') (x : Ω)
    (f : (ℕ → Measure Ω) → Ω → ℝ) (c : ℝ) :=
  ∃ j, x ∈ (I j).retained ∧ (I j).cost = f ∧ (I j).cap ≤ c

def Paid (I : Fin l → Item.{u, _, _, _} v u') (x : Ω) (b : ℕ → Measure Ω) (t : ℝ) :=
  ∀ j, x ∈ (I j).retained → (I j).cost b x ≤ (I j).cap+t

omit [MeasurableSpace Y] [MeasurableSpace A] in
lemma Matched.le (h : Matched I x f c) (hp : Paid I x b t) :
    f b x ≤ c + t := by
  obtain ⟨j,hj,rfl,hc⟩ := h
  exact (hp j hj).trans (add_le_add_left hc t)

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y] [StandardBorelSpace A]

theorem menu (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (hu : Measurable u') (I : ∀ n, Fin (H n) → Item.{u, _, _, _} v u') :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      Paid (I n) x (beliefs μ v u' x) (priceAt n (H n)) := by
  apply together μ (N := H) (fun n i t x ↦ x ∈ (I n i).retained →
    (I n i).cost (beliefs μ v u' x) x ≤ (I n i).cap+t)
  intro n i t
  simp only [Classical.not_imp]
  exact ((I n i).witness.spent μ hv hu (I n i).measurable t).trans
    (le_mul_of_one_le_left' (by norm_num))

end Menu

end MeshCounts
end
