import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Topology.Order.IntermediateValue
import SelectedLocations

/-! ### EraseSplit -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

lemma continuous_mass {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (h : ∀ t, μ {w | f w = t} = 0) :
    Continuous fun t ↦ μ {w | f w ≤ t} := by
  let F := fun t : ℝ ↦ {w | f w ≤ t}.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hm (t : ℝ) : MeasurableSet {w | f w ≤ t} := measurableSet_le hf measurable_const
  have he (t : ℝ) : μ {w | f w ≤ t} = ∫⁻ w, F t w ∂μ := by
    unfold F
    rw [lintegral_indicator (hm t)]
    simp
  simp_rw [he]
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Eventually.of_forall fun u ↦ measurable_const.indicator (hm u))
    (Eventually.of_forall fun u ↦ ae_of_all μ fun w ↦ ?_) (by simp) ?_
  · exact indicator_le_self' (fun _ _ ↦ zero_le_one) w
  filter_upwards [show ∀ᵐ w ∂μ, f w ≠ t by simpa only [ae_iff, not_not] using h t] with w hw
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hw with hl | hr
  · filter_upwards [lt_mem_nhds hl] with y hy
    have hy' : f w < y := hy
    simp only [F,indicator,mem_setOf_eq,if_pos hl.le,if_pos hy'.le]
  filter_upwards [gt_mem_nhds hr] with y hy
  have hy' : y < f w := hy
  simp only [F,indicator,mem_setOf_eq,if_neg hr.not_ge,if_neg hy'.not_ge]

/-- Thin an event by an observable with atomless distribution on that event.
There is no auxiliary random variable. -/
theorem portion {μ : Measure Ω} [IsFiniteMeasure μ] [StandardBorelSpace X]
    {f : Ω → X} (hf : Measurable f) {S : Set Ω}
    (h : ∀ x, μ ({w | f w = x} ∩ S) = 0) {u : ℝ≥0∞} (hu : u ≤ μ S) :
    ∃ B : Set X, MeasurableSet B ∧ μ (f ⁻¹' B ∩ S) = u := by
  obtain ⟨g,hg⟩ := exists_measurableEmbedding_real X
  let k := fun x ↦ arctan (g x)
  have hk : Measurable k := continuous_arctan.measurable.comp hg.measurable
  have hi : Function.Injective k := arctan_injective.comp hg.injective
  have he (t) : (μ.restrict S) {w | (k ∘ f) w = t} = 0 := by
    rw [Measure.restrict_apply (measurableSet_eq_fun (hk.comp hf) measurable_const)]
    by_cases ht : t ∈ range k
    · obtain ⟨x,rfl⟩ := ht
      simpa only [Function.comp_apply,hi.eq_iff] using h x
    have ha (w) : k (f w) ≠ t := fun hz ↦ ht ⟨_,hz⟩
    simp [Function.comp_apply,ha]
  have hc := continuous_mass (hk.comp hf) he
  obtain ⟨t,ht⟩ := intermediate_value_univ (-(π / 2)) (π / 2) hc (show u ∈ _ from by
    refine ⟨?_,?_⟩
    · simp [Function.comp_apply,k,(neg_pi_div_two_lt_arctan _).not_ge]
    · simpa [Function.comp_apply,k,(arctan_lt_pi_div_two _).le] using hu)
  have hb : MeasurableSet (k ⁻¹' Iic t) := hk measurableSet_Iic
  refine ⟨_,hb,?_⟩
  rw [← Measure.restrict_apply (hf hb)]
  exact ht

end FlagRecovery.Erasure
end

/-! ### EraseLevel -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

variable {A : Type*} [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {b : ℕ} {P : Set (ℕ → A)}


def mark (B : Set (ℕ → Bool)) (s : ℕ → Bool) :=
  s 0 = true ∧ s ∈ B

def hidden (b : ℕ) (P : Set (ℕ → A)) (B : Set (ℕ → Bool)) :=
  {w | mark B (sites b P w)}

lemma mark_event {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    MeasurableSet {s | mark B s} :=
  (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter hB

omit [Finite A] [MeasurableSingletonClass A] in
lemma hidden_event (hp : MeasurableSet P) {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    MeasurableSet (hidden b P B) := sites_measurable hp (mark_event hB)

/-- The public selected locations suffice to prescribe the exact probability
of hiding the current word. No randomized acceptance step is required. -/
theorem exact_level (hr : reads b P) (hp : 0 < iid p P) (h1 : iid p P < 1)
    (hb : 0 < b) (hg : ∀ᵐ w ∂iid p, gaps b (hits P w)) :
    ∃ u : ℝ≥0∞, 0 < u ∧ ∀ r ≤ u, ∃ B : Set (ℕ → Bool),
      MeasurableSet B ∧ iid p (hidden b P B) = r := by
  let S := {w | sites b P w 0 = true}
  refine ⟨iid p S,site_positive hr hp hb hg,fun r hu ↦ ?_⟩
  have hnull (s) : iid p ({w | sites b P w = s} ∩ S) = 0 :=
    measure_mono_null inter_subset_left (fixed_sites_null hr hp h1 hb hg s)
  obtain ⟨B,hB,he⟩ := portion (sites_measurable hr.measurable) hnull hu
  exact ⟨B,hB,by rw [inter_comm] at he; exact he⟩

end FlagRecovery.Erasure
end

/-! ### EraseWords -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

variable {A : Type*} {u v w : ℕ → A} {m n : ℕ}

def begins (n : ℕ) (u : ℕ → A) := {w : ℕ → A | ∀ i < n, w i = u i}

lemma begins_reads (n : ℕ) (u : ℕ → A) : reads n (begins n u) := by
  intro x y he
  exact ⟨fun h i hi ↦ (he i hi).symm.trans (h i hi),fun h i hi ↦ (he i hi).trans (h i hi)⟩

def glue (n : ℕ) (u w : ℕ → A) (i : ℕ) : A := if i < n then u i else w (i-n)

@[simp] lemma glue_tail (n : ℕ) (u w : ℕ → A) : tailSeq n (glue n u w) = w := by
  funext i
  simp [tailSeq,glue]

lemma glue_begins (n : ℕ) (u w : ℕ → A) : glue n u w ∈ begins n u :=
  fun _ hi ↦ if_pos hi

lemma restore (h : w ∈ begins n u) : glue n u (tailSeq n w) = w := by
  funext i
  by_cases hi : i < n
  · exact (if_pos hi).trans (h _ hi).symm
  exact (if_neg hi).trans (congrArg w (Nat.sub_add_cancel (not_lt.mp hi)))

variable [MeasurableSpace A]

@[fun_prop] lemma glue_map (n : ℕ) (u : ℕ → A) : Measurable (glue n u) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  unfold glue
  by_cases h : i < n
  · simp only [if_pos h]; exact measurable_const
  simp only [if_neg h]
  exact measurable_pi_apply _

variable [MeasurableSingletonClass A]

lemma prefix_mass (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) (u : ℕ → A) :
    iid p (begins n u) = ∏ i ∈ Finset.range n, p {u i} := by
  have he : begins n u = ((Finset.range n : Finset ℕ) : Set ℕ).pi (fun i ↦ {u i}) := by
    ext w
    simp [begins,Set.mem_pi]
  rw [he]
  exact Measure.infinitePi_pi _ (fun i _ ↦ measurableSet_singleton (u i))

lemma prefix_pos {p : Measure A} [IsProbabilityMeasure p] (h : ∀ a, 0 < p {a})
    (n : ℕ) (u : ℕ → A) : 0 < iid p (begins n u) := by
  rw [prefix_mass]
  exact pos_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun i _ ↦ (h (u i)).ne'

end FlagRecovery.Erasure
end

/-! ### EraseKit -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

/-- Only the first len letters of u and v are used. Their first
letters also give the two symbols of the common marker. -/
structure Kit (A : Type*) where
  len : ℕ
  delay : ℕ
  u : ℕ → A
  v : ℕ → A
  length : 0 < len
  gap : len ≤ delay
  first : u 0 ≠ v 0

namespace Kit

variable {A : Type*} (K : Kit A)

def width := K.len + K.delay + 1

lemma width_pos : 0 < K.width := Nat.succ_pos _

def candidate := {w : ℕ → A | (w ∈ begins K.len K.u ∨ w ∈ begins K.len K.v) ∧
  w K.len = K.u 0 ∧ ∀ j, 0 < j → j ≤ K.delay → w (K.len+j) = K.v 0}

lemma local_test : reads K.width K.candidate := by
  intro x y h
  have a : ∀ i < K.len, x i = y i := fun i hi ↦ h i (by unfold width; omega)
  have hu := begins_reads K.len K.u x y a
  have hv := begins_reads K.len K.v x y a
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  refine and_congr (or_congr hu hv) <| and_congr ?_ ?_
  · rw [h K.len (by unfold width; omega)]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ imp_congr_right fun hi ↦ ?_
  rw [h (K.len+i) (by unfold width; omega)]

lemma rigid {w : ℕ → A} (hw : w ∈ K.candidate) (j : ℕ) (hj : 0 < j) (hj' : j ≤ K.delay) :
    tailSeq j w ∉ K.candidate :=
  fun h ↦ K.first (h.2.1.symm.trans (hw.2.2 j hj hj'))

lemma same_candidate {x y : ℕ → A} (hx : x ∈ K.candidate) (hy : y ∈ K.candidate)
    (ht : tailSeq K.len x = tailSeq K.len y) : hits K.candidate x = hits K.candidate y := by
  ext j
  change tailSeq j x ∈ K.candidate ↔ tailSeq j y ∈ K.candidate
  by_cases hj : j = 0
  · subst j
    exact iff_of_true hx hy
  by_cases ha : j ≤ K.delay
  · exact iff_of_false (K.rigid hx j (by omega) ha) (K.rigid hy j (by omega) ha)
  have he : tailSeq j x = tailSeq j y := by
    funext i
    have hg := K.gap
    have h := congrFun ht (i+j-K.len)
    simpa only [tailSeq,Nat.sub_add_cancel (show K.len ≤ i+j by omega)] using h
  rw [he]

lemma insert_word {u : ℕ → A} (hu : u = K.u ∨ u = K.v)
    {w : ℕ → A} (hw : w ∈ K.candidate) :
    glue K.len u (tailSeq K.len w) ∈ K.candidate := by
  have h : ∀ j ≥ K.len, glue K.len u (tailSeq K.len w) j = w j := by
    intro j hj
    simp [glue,tailSeq,not_lt_of_ge hj,Nat.sub_add_cancel hj]
  refine ⟨?_,(h _ le_rfl).trans hw.2.1,fun j hj hu ↦
    (h _ (by omega)).trans (hw.2.2 j hj hu)⟩
  rcases hu with rfl | rfl
  · exact Or.inl (glue_begins _ _ _)
  exact Or.inr (glue_begins _ _ _)

end Kit

end FlagRecovery.Erasure
end

/-! ### EraseSupport -/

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


lemma realizes : ∃ x, x ∈ K.candidate := by
  refine ⟨glue K.len K.u (fun i ↦ if i = 0 then K.u 0 else K.v 0),
    Or.inl (glue_begins _ _ _),by simp [glue],fun j hj _ ↦ ?_⟩
  simp [glue,show ¬ K.len+j < K.len by omega, Nat.ne_of_gt hj]

lemma avoids {w : ℕ → A} (h : w ∈ begins (2*K.width) (fun _ ↦ K.v 0))
    (i : ℕ) (hi : i < K.width) : tailSeq i w ∉ K.candidate := by
  have he := h (K.len+i) (by unfold width at *; omega)
  exact fun hc ↦ K.first (hc.2.1.symm.trans he)

variable [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p]

omit [Finite A] in
lemma usable (hp : ∀ a, 0 < p {a}) : 0 < iid p K.candidate := by
  obtain ⟨x,hx⟩ := K.realizes
  exact (prefix_pos hp K.width x).trans_le <| measure_mono fun y hy ↦
    (K.local_test y x hy).mpr hx

lemma not_everywhere (hp : ∀ a, 0 < p {a}) : iid p K.candidate < 1 := by
  have h : 0 < iid p K.candidateᶜ := (prefix_pos hp (2*K.width) (fun _ ↦ K.v 0)).trans_le <|
    measure_mono fun _ hy ↦ K.avoids hy 0 K.width_pos
  have he := prob_compl_eq_one_sub (μ := iid p) K.local_test.measurable.compl
  rw [compl_compl] at he
  rw [he]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h.ne'

lemma regular (hp : ∀ a, 0 < p {a}) :
    ∀ᵐ w ∂iid p, gaps K.width (hits K.candidate w) :=
  gaps_of (begins_reads _ _) (prefix_pos hp _ _) fun _ h ↦ K.avoids h

theorem tune (hp : ∀ a, 0 < p {a}) :
    ∃ u : ℝ≥0∞, 0 < u ∧ ∀ r ≤ u, ∃ B : Set (ℕ → Bool),
      MeasurableSet B ∧ iid p (hidden K.width K.candidate B) = r :=
  exact_level K.local_test (K.usable hp) (K.not_everywhere hp) K.width_pos (K.regular hp)

end Kit

end FlagRecovery.Erasure
end
