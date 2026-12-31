import Paired.Endpoint
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Ordered iid words and the cost of their linear parts -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Pullback
open Paired
universe u

section Letters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]

def rename (m : Paired.Action p μ z n) {e : V ≃ᵐ W} (h : MeasurePreserving e q p) :
    Paired.Action q μ z n where
  step t := m.step (e t.1,t.2)
  law := m.law.comp (h.prod (MeasurePreserving.id μ))
  A v := m.A (e v)
  B v := m.B (e v)
  trans v := m.trans (e v)
  left v := m.left (e v)
  point v := m.point (e v)
  normal v := m.normal (e v)

def emptyAction (p : Measure W) [IsProbabilityMeasure p] (μ : Measure X)
    [IsProbabilityMeasure μ] (z n : X → E) : Paired.Action p μ z n where
  step := Prod.snd
  law := measurePreserving_snd
  A _ := ContinuousLinearMap.id ℝ E
  B _ := ContinuousLinearMap.id ℝ E
  trans _ := 0
  left _ _ := rfl
  point _ _ := (add_zero _).symm
  normal _ _ := by
    letI := FiniteDimensional.complete ℝ E
    exact ⟨1,by rw [ContinuousLinearMap.adjoint_id,one_smul]; rfl⟩

abbrev words (p : Measure W) (k : ℕ) := Measure.pi (fun _ : Fin k ↦ p)

def separate (W : Type u) [MeasurableSpace W] (k : ℕ) :
    (Fin (k+1) → W) ≃ᵐ W × (Fin k → W) :=
  MeasurableEquiv.piFinSuccAbove (fun _ ↦ W) 0

lemma splitLaw (p : Measure W) [IsProbabilityMeasure p] (k : ℕ) :
    MeasurePreserving (separate W k) (words p (k+1)) (p.prod (words p k)) :=
  measurePreserving_piFinSuccAbove (fun _ ↦ p) 0

def word (m : Paired.Action p μ z n) : (k : ℕ) → Paired.Action (words p k) μ z n
  | 0 => emptyAction _ μ z n
  | k+1 => rename (m.join (word m k)) (splitLaw p k)

lemma word_rec (m : Paired.Action p μ z n) (k : ℕ) (w : Fin (k+1) → W) (x : X) :
    (word m (k+1)).step (w,x) = m.step (w 0,(word m k).step (fun i ↦ w i.succ,x)) := by
  change m.step (w 0,(word m k).step (fun i ↦ w (Fin.succAbove 0 i),x)) = _
  simp only [Fin.zero_succAbove]

end Letters

section Cost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {s r : ℝ}

omit [IsProbabilityMeasure p] [BorelSpace E] [BorelSpace (Endo E)] in
lemma rename_coeff (hm : Coeff m s) {e : V ≃ᵐ W} (h : MeasurePreserving e q p) :
    Coeff (rename m h) s :=
  ⟨hm.mA.comp h.measurable,hm.mB.comp h.measurable,hm.mt.comp h.measurable,
    (h.integrable_comp hm.moment.aestronglyMeasurable).mpr hm.moment⟩

lemma word_coeff (hm : Coeff m s) (hs : 0 < s) (k : ℕ) : Coeff (word m k) s := by
  induction k with
  | zero =>
    exact ⟨measurable_const,measurable_const,measurable_const,integrable_const
      (amount (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E) 0 ^ s)⟩
  | succ k ih => exact rename_coeff (hm.join ih hs) (splitLaw p k)

theorem word_matrix [Nontrivial E] (hm : Coeff m s) (hs : 0 < s)
    (h : (∫ w, ‖m.A w‖^s ∂p) ≤ r) (k : ℕ) :
    (∫ w, ‖(word m k).A w‖^s ∂words p k) ≤ r^k := by
  induction k with
  | zero =>
    simp [word,emptyAction,ContinuousLinearMap.norm_id]
  | succ k ih =>
    rw [pow_succ']
    refine le_trans ((splitLaw p k).integral_comp'
      (fun v ↦ ‖(m.join (word m k)).A v‖^s)).le ?_
    have hz : 0 ≤ (∫ w, ‖m.A w‖^s ∂p) :=
      integral_nonneg fun _ ↦ by positivity
    exact (hm.submul (word_coeff hm hs k) hs).trans
      (mul_le_mul h ih (integral_nonneg fun _ ↦ by positivity) (hz.trans h))

omit [IsProbabilityMeasure μ] in
lemma matrix_power [Nontrivial E] (hm : Coeff m s) (hs : 0 < s)
    (ha : (∫ w, Real.log ‖m.A w‖ ∂p) < 0) :
    ∃ a r : ℝ, 0 < a ∧ a ≤ 1 ∧ a ≤ s ∧ 0 < r ∧ r < 1 ∧ Coeff m a ∧
      (∫ w, ‖m.A w‖^a ∂p) ≤ r := by
  obtain ⟨a,r,h₀,h₁,hle,hr,hr',h⟩ := common_power
    (fun w ↦ amount_big (m.A w) (m.B w) (m.trans w)) hs hm.moment (neg_pos.mpr ha)
  refine ⟨a,(1+r)/2,h₀,h₁,hle,by positivity,by linarith,hm.lower hle,?_⟩
  have hh (w : W) : |Real.log ‖m.A w‖| ≤ 4*Real.log (size m w) := by
    have hk := (m.matrix_log w).2
    linarith [abs_nonneg (Real.log ‖m.A w‖)]
  apply le_trans _ (show r ≤ (1+r)/2 by linarith)
  apply le_trans _ (h _ hh (by rw [neg_neg])).2
  apply le_of_eq
  apply integral_congr_ae
  exact ae_of_all _ fun w ↦ by
    dsimp only
    rw [Real.rpow_def_of_pos (m.matrix_log w).1,mul_comm]

end Cost

end Pullback
end
