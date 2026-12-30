import FairLetters
import DisplayedPrefixes

/-! ### ErasePair -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z}
    {B : Set Y} {E : Set Ω} {S : Set Z} {q : ℝ≥0∞}

/-- Both orientations of the pair contribute. -/
lemma opposite {Q : Measure Z} [IsProbabilityMeasure Q]
    {T : Set Z} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hd : Disjoint S T)
    (hz : (2 : ℝ≥0∞)⁻¹ ≤ Q S) (hz' : (2 : ℝ≥0∞)⁻¹ ≤ Q T)
    {c : Z × Z → ℝ≥0∞}
    (hc : ∀ x ∈ S, ∀ y ∈ T, q ≤ c (x,y) ∧ q ≤ c (y,x)) :
    q * (2 : ℝ≥0∞)⁻¹ ≤ cross Q Q c := by
  let E := S ×ˢ T ∪ T ×ˢ S
  have he : MeasurableSet E := (hs.prod ht).union (ht.prod hs)
  have hl : E.indicator (fun _ ↦ q) ≤ c := by
    intro z
    by_cases h : z ∈ E
    · rw [indicator_of_mem h]
      rcases h with h | h
      · exact (hc _ h.1 _ h.2).1
      exact (hc _ h.2 _ h.1).2
    rw [indicator_of_notMem h]
    exact zero_le _
  have hsep : Disjoint (S ×ˢ T) (T ×ˢ S) :=
    disjoint_left.mpr fun _ h h' ↦ disjoint_left.mp hd h.1 h'.1
  have hu : (2 : ℝ≥0∞)⁻¹ ≤ Q.prod Q E := by
    unfold E
    rw [measure_union hsep (ht.prod hs),Measure.prod_prod,Measure.prod_prod]
    refine le_trans ?_ (add_le_add (mul_le_mul' hz hz') (mul_le_mul' hz' hz))
    rw [← two_mul,← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by finiteness),one_mul]
  have h := mul_le_mul_right hu q
  rw [← lintegral_indicator_const he] at h
  exact h.trans (lintegral_mono hl)

end FlagRecovery.Erasure
end

/-! ### EraseEpisode -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

namespace Kit

variable {A : Type*} (K : Kit A)


open PairCost

variable [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {B : Set (ℕ → Bool)}
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {g : (ℕ → A) → Z} {c : Z × Z → ℝ≥0∞}

theorem episode (hp : ∀ a, 0 < p {a}) (he : K.equal_mass p)
    (hB : MeasurableSet B) (hg : Measurable g)
    {n : ℕ} {u : ℕ → A} {d : ℝ≥0∞} (hn : n < K.width) (hc : K.pays g c n u d) :
    ∀ᵐ w ∂iid p, K.showAt B w ∈ after B n u →
      d * (2:ℝ≥0∞)⁻¹ ≤ cross
        (posterior (iid p) (K.showAt B) g (K.showAt B w))
        (posterior (iid p) (K.showAt B) g (K.showAt B w)) c := by
  rcases hc with rfl | ⟨S,T,hs,ht,hd,hu,hv,hc⟩
  · simp
  have ha := (K.prefix_fair hp he hB hn u (Or.inl rfl)).actual
    (K.show_map hB) hg (after_event hB n u) hs hu
  have hb := (K.prefix_fair hp he hB hn u (Or.inr rfl)).actual
    (K.show_map hB) hg (after_event hB n u) ht hv
  filter_upwards [ha,hb] with w hw hw' hh
  exact opposite hs ht hd (hw hh) (hw' hh) hc

end Kit

end FlagRecovery.Erasure
end

/-! ### EraseSeveral -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

namespace Kit

variable {A : Type*} (K : Kit A)


open PairCost

variable [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {B : Set (ℕ → Bool)}
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {g : (ℕ → A) → Z} {c : Z × Z → ℝ≥0∞}

variable {ι : Type*} [Fintype ι] {n : ι → ℕ} {u : ι → ℕ → A} {d : ι → ℝ≥0∞}

/-- One single record realizes the lower bounds for all listed words.
No restriction to prefix-free lists is needed. -/
theorem several (hp : ∀ a, 0 < p {a}) (he : K.equal_mass p)
    (hB : MeasurableSet B) (hg : Measurable g) (hc : Measurable c)
    (hn : ∀ i, n i < K.width)
    (hu : ∀ i j, n i = n j → (∀ k < n i, u i k = u j k) → i = j)
    (hd : ∀ i, K.pays g c (n i) (u i) (d i)) :
    (∑ i, d i * iid p (begins (n i) (u i))) *
      ((2 : ℝ≥0∞)⁻¹ * iid p (hidden K.width K.candidate B)) ≤
        dispersion (iid p) (K.showAt B) g (fun y ↦ c y.2) := by
  classical
  let E := fun i ↦ K.showAt B ⁻¹' after B (n i) (u i)
  have hm (i) : MeasurableSet (E i) := K.show_map hB (after_event hB _ _)
  let f := fun i ↦ (E i).indicator (fun _ ↦ d i * (2:ℝ≥0∞)⁻¹)
  let Q := posterior (iid p) (K.showAt B) g
  let F := atCost Q Q (fun y ↦ c y.2)
  have hF : Measurable F := measurable_atCost (hc.comp measurable_snd)
  have hl : (fun w ↦ ∑ i, f i w) ≤ᵐ[iid p] F ∘ K.showAt B := by
    have ha := ae_all_iff.mpr fun i ↦ K.episode hp he hB hg (hn i) (hd i)
    filter_upwards [ha] with w hw
    by_cases hy : ∃ i, w ∈ E i
    · obtain ⟨j,hj⟩ := hy
      have he' (i : ι) (_ : i ∈ Finset.univ) (hij : i ≠ j) : f i w = 0 := by
        apply indicator_of_notMem
        intro hi
        have hx := K.unique_prefix (hn i) (hn j) hi hj
        exact hij (hu i j hx.1 hx.2)
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) he']
      unfold f
      rw [indicator_of_mem hj]
      exact hw j hj
    have hz (i) : f i w = 0 := indicator_of_notMem (fun h ↦ hy ⟨i,h⟩) _
    simp only [hz,Finset.sum_const_zero,zero_le]
  have h := lintegral_mono_ae hl
  rw [lintegral_finset_sum (f := f) _ (fun i _ ↦ measurable_const.indicator (hm i))] at h
  change _ ≤ ∫⁻ y, F y ∂(iid p).map (K.showAt B)
  rw [lintegral_map hF (K.show_map hB)]
  refine le_trans ?_ h
  rw [Finset.sum_mul]
  refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hy : iid p (E i) = iid p (begins (n i) (u i)) *
      iid p (hidden K.width K.candidate B) := by
    unfold E
    rw [K.after_preimage (hn i),factor p (begins_reads _ _)
      (hidden_event K.local_test.measurable hB)]
  unfold f
  rw [lintegral_indicator_const (hm i),hy]
  ac_rfl

end Kit

end FlagRecovery.Erasure
end
