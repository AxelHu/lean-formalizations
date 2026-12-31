import Thickness.Blocks
import Atlas.Resampling

/-! # Controlling rare words with only a first moment -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Thickness

section LetterSum

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

open LocalTest.Masked.Atlas
variable {A : Type*} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p] {n : ℕ}

def additive (f : A → ℝ) (x : Fin n → A) := ∑ j, f (x j)

theorem sample (p : Measure A) [IsProbabilityMeasure p] (j : Fin n) :
    MeasurePreserving (fun a : Fin n → A => a j) (blockLaw p n) p := by
  refine ⟨measurable_pi_apply j,?_⟩
  rw [blockLaw,Measure.map_map (measurable_pi_apply j) (measurable_takeWord n)]
  have hf : MeasurePreserving first (iid p) p := ⟨measurable_first,first_law p⟩
  simpa [first,tailSeq,takeWord,Function.comp_def] using
    (hf.comp (shift_law p j.val)).map_eq

theorem letter_integrable {f : A → ℝ} (hi : Integrable f p) (j : Fin n) :
    Integrable (fun a : Fin n → A => f (a j)) (blockLaw p n) :=
  ((sample p j).integrable_comp hi.aestronglyMeasurable).mpr hi

theorem additive_int {f : A → ℝ} (hi : Integrable f p) (n : ℕ) :
    Integrable (additive (n := n) f) (blockLaw p n) :=
  integrable_finset_sum _ (fun j _ => letter_integrable hi j)

theorem additive_mean {f : A → ℝ} (hi : Integrable f p) (n : ℕ) :
    (∫ x, additive f x ∂blockLaw p n) = (n:ℝ) * ∫ a, f a ∂p := by
  have h (j : Fin n) : (∫ x, f (x j) ∂blockLaw p n) = ∫ a, f a ∂p := by
    have hj := sample p j
    have hh := hi.aestronglyMeasurable
    rw [← hj.map_eq] at hh
    have e := integral_map hj.measurable.aemeasurable hh
    rw [hj.map_eq] at e
    exact e.symm
  unfold additive
  rw [integral_finset_sum _ (f := fun j (a : Fin n → A) => f (a j)) (fun j _ => letter_integrable hi j)]
  simp [h]

variable {G : Type*} [Monoid G] {f : G → ℝ}

omit [MeasurableSpace A] in
theorem additive_product (L : A → G) (h₀ : f 1 = 0)
    (h : ∀ P Q, f (P*Q) = f P + f Q) (x : Fin n → A) :
    f (position L x) = additive (f ∘ L) x := by
  induction n with
  | zero => simp [additive,position,h₀]
  | succ n ih =>
    rw [position_step,h,ih,additive,additive,Fin.sum_univ_succ]
    rfl

omit [MeasurableSpace A] in
theorem subadd_product (L : A → G) (h₀ : f 1 = 0)
    (h : ∀ P Q, f (P*Q) ≤ f P + f Q) (x : Fin n → A) :
    f (position L x) ≤ additive (f ∘ L) x := by
  induction n with
  | zero => simp [additive,position,h₀]
  | succ n ih =>
    rw [position_step,additive,Fin.sum_univ_succ]
    exact (h _ _).trans (add_le_add_right (ih _) _)

end LetterSum

section Truncate

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

open LocalTest.Masked.Atlas
variable {A : Type*} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p] {n : ℕ}

omit [IsProbabilityMeasure p] in
/-- A single cut of a one-letter cost works simultaneously at every
word length. -/
theorem cut_letter {f : A → ℝ} (hf : Measurable f) (hn : ∀ a, 0 ≤ f a)
    (hi : Integrable f p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : A → ℝ) (K : ℝ), 0 < K ∧ Integrable g p ∧
      (∀ a, 0 ≤ g a) ∧ (∀ a, f a ≤ g a + K) ∧ (∫ a, g a ∂p) ≤ ε := by
  let E := fun n : ℕ => {a | (n:ℝ) ≤ f a}
  have he (k) : MeasurableSet (E k) := measurableSet_le measurable_const hf
  have ht : Tendsto (fun k => ∫ a, (E k).indicator f a ∂p) atTop
      (𝓝 (∫ _ : A, (0:ℝ) ∂p)) := by
    apply tendsto_integral_of_dominated_convergence (fun a => ‖f a‖)
      (fun k => (hi.indicator (he k)).aestronglyMeasurable) hi.norm
    · exact fun k => ae_of_all _ fun _ => norm_indicator_le_norm_self _ _
    apply ae_of_all
    intro a
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (f a))] with k hk
    exact (indicator_of_notMem (show a ∉ E k from not_le.mpr hk) f).symm
  rw [integral_zero] at ht
  obtain ⟨k,hk,hk'⟩ := ((ht.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  refine ⟨(E k).indicator f,k,by positivity,hi.indicator (he k),?_,?_,hk.le⟩
  · intro a
    exact indicator_nonneg (fun x _ => hn x) _
  intro a
  by_cases h : a ∈ E k
  · rw [indicator_of_mem h]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  rw [indicator_of_notMem h,zero_add]
  exact le_of_not_ge h

theorem on_small_events {f : A → ℝ} (hf : Measurable f) (hn : ∀ a, 0 ≤ f a)
    (hi : Integrable f p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (E : Set (Fin n → A)), MeasurableSet E →
    (blockLaw p n).real E ≤ δ →
    (∫ a, E.indicator (additive f) a ∂blockLaw p n) ≤ n * ε := by
  obtain ⟨g,K,hK,hg,hg',hfg,hcost⟩ := cut_letter hf hn hi (half_pos hε)
  refine ⟨ε/2/K,by positivity,?_⟩
  intro n E he hp
  have hq : (blockLaw p n).real E * K ≤ ε/2 := (le_div_iff₀ hK).mp hp
  have hb (a : Fin n → A) : E.indicator (additive f) a ≤
      additive g a + E.indicator (fun _ => (n:ℝ)*K) a := by
    by_cases h : a ∈ E
    · rw [indicator_of_mem h,indicator_of_mem h]
      have h₁ := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => hfg (a i))
      simpa only [additive,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul] using h₁
    rw [indicator_of_notMem h,indicator_of_notMem h,add_zero]
    exact Finset.sum_nonneg fun _ _ => hg' _
  have hh := integral_mono ((additive_int hi n).indicator he)
    ((additive_int hg n).add ((integrable_const ((n:ℝ)*K)).indicator he)) hb
  refine hh.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (additive_int hg n) ((integrable_const _).indicator he),additive_mean hg n,
    integral_indicator_const _ he,smul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) n)]

end Truncate

end LocalTest.Masked.Thickness
end
