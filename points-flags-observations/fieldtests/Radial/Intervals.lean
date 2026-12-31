import Radial.Pulse

/-! # Many labels and both signs in a single band -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Radial
open LocalTest.Masked.Directions

section Marked

open Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a w : Ω → ℝ} {q h H r : ℝ} {K : ℕ}

variable [IsFiniteMeasure μ] {L : ℝ}

theorem Modes.list (P : Modes μ a w h H q) (hh : 0 < h) (hk : 0 < K)
    (hc : K * h ≤ H) (hr : K * h * r ≤ 1) {D : Set ℝ} (hD : Intervals D L r) :
    μ.real {x | 1 ≤ w x ∧ a x ∈ D} ≤ 2 * L * ((∫ x, w x ∂μ) / K + q) := by
  obtain ⟨V,hv,hcover⟩ := hD
  let G := fun z : ℝ ↦ {x | 1 ≤ w x ∧ |a x - z| ≤ r}
  refine le_trans ?_ ((measureReal_biUnion_finset_le (μ := μ) V G).trans ?_)
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    obtain ⟨z,hz,hx'⟩ := hcover _ hx.2
    exact mem_iUnion₂.mpr ⟨z,hz,hx.1,hx'⟩
  apply le_trans (sum_le_card_nsmul _ _ _ (fun z _ ↦ P.window hh hk hc hr z))
  rw [nsmul_eq_mul,← mul_assoc,mul_comm _ (2:ℝ)]
  have hp : 0 ≤ ∫ x, w x ∂μ := integral_nonneg P.nonneg
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num))
    (add_nonneg (by positivity) P.floor)

variable {J : Type*} [Fintype J] {W : J → Ω → ℝ} {B : ℝ}

/-- Only the oscillatory error is charged once per direction.
The diagonal cost uses the integrated angular multiplicity. -/
theorem marked (P : ∀ j, Modes μ a (W j) h H q) (hh : 0 < h) (hk : 0 < K)
    (hc : K * h ≤ H) (hr : K * h * r ≤ 1) (hL : 0 ≤ L)
    (hb : (∑ j, ∫ x, W j x ∂μ) ≤ B) {D : J → Set ℝ} (hD : ∀ j, Intervals (D j) L r)
    {E : Set Ω} (he : ∀ x ∈ E, ∃ j, 1 ≤ W j x ∧ a x ∈ D j) :
    μ.real E ≤ 2 * L * (B / K + Fintype.card J * q) := by
  let G := fun j ↦ {x | 1 ≤ W j x ∧ a x ∈ D j}
  refine le_trans ?_ ((measureReal_iUnion_fintype_le (μ := μ) G).trans ?_)
  · exact measureReal_mono fun x hx ↦ mem_iUnion.mpr (he x hx)
  apply le_trans (Finset.sum_le_sum fun j _ ↦ (P j).list hh hk hc hr (hD j))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div,sum_const,
    card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right hb
    (Nat.cast_nonneg _)) _) (by positivity)

end Marked

section LogCover

open Finset

variable {D : Set ℝ} {S L r R : ℝ}

lemma upper_log {x y : ℝ} (hs : 0 < S) (hx : S ≤ x) (hy : S ≤ y) :
    log x - log y ≤ |x-y| / S := by
  have hp := hs.trans_le hx
  have hq := hs.trans_le hy
  rw [← log_div hp.ne' hq.ne']
  apply (log_le_sub_one_of_pos (div_pos hp hq)).trans
  rw [← div_self hq.ne',← sub_div]
  exact (div_le_div_of_nonneg_right (le_abs_self _) hq.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) hs hy)

theorem log_lipschitz {x y : ℝ} (hs : 0 < S) (hx : S ≤ x) (hy : S ≤ y) :
    |log x - log y| ≤ |x-y| / S := by
  rw [abs_sub_le_iff]
  exact ⟨upper_log hs hx hy,by rw [abs_sub_comm x];exact upper_log hs hy hx⟩

/-- A single list handles both signs. Clamping centres before taking
logs avoids any loss in width even when the list reaches the origin. -/
theorem log_cover (h : Intervals D L r) (hs : 0 < S) (b : ℝ) :
    Intervals {t | ∃ s ∈ D, S ≤ |s| ∧ t = log |s| + b} L (r/S) := by
  classical
  obtain ⟨V,hv,hc⟩ := h
  let F := fun c : ℝ ↦ log (max |c| S) + b
  refine ⟨V.image F,(Nat.cast_le.mpr card_image_le).trans hv,?_⟩
  rintro t ⟨s,hD,hS,rfl⟩
  obtain ⟨c,hm,he⟩ := hc s hD
  refine ⟨_,mem_image_of_mem F hm,?_⟩
  have ha := abs_max_sub_max_le_abs |s| |c| S
  rw [max_eq_left hS] at ha
  simp only [F,add_sub_add_right_eq_sub]
  exact (log_lipschitz hs hS (le_max_right _ _)).trans
    (div_le_div_of_nonneg_right (ha.trans ((abs_abs_sub_abs_le_abs_sub _ _).trans he)) hs.le)

/-- Unions only pay for the reachable coarse cells. -/
theorem collect {C : Type*} (V : Finset C) {U : ℝ} (hu : (V.card:ℝ) ≤ U)
    (hl : 0 ≤ L) {E : C → Set ℝ} (h : ∀ c, Intervals (E c) L r) :
    Intervals (⋃ c ∈ V, E c) (U*L) r := by
  classical
  choose g hg hf using h
  refine ⟨V.biUnion g,?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr card_biUnion_le)
    rw [Nat.cast_sum]
    apply le_trans (sum_le_card_nsmul _ _ _ fun c _ ↦ hg c)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hu hl
  intro x hx
  obtain ⟨c,hc,he⟩ := mem_iUnion₂.mp hx
  obtain ⟨z,hz,hr⟩ := hf c x he
  exact ⟨z,mem_biUnion.mpr ⟨c,hc,hz⟩,hr⟩

end LogCover

section Hit

open Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a w : Ω → ℝ} {q h H r : ℝ} {K : ℕ}

variable {J C A E : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : J → Ω → ℝ} {S L R B U : ℝ}
    {X : C → A → E} {v : C → J → E} {g : C → J → Finset A}

def cost (m K : ℕ) (B U L q : ℝ) := 2 * (U*L) * (B / K + m * q)

/-- The witness includes the *actual* signed scalar in fine units.
No restriction on its integer log part or on the value of the
reference point is needed. -/
def Strike (g : C → J → Finset A) (X : C → A → E) (v : C → J → E)
    (Z : C → E) (V : Finset C) (S R b : ℝ) (j : J) (t : ℝ) : Prop :=
  ∃ c ∈ V, ∃ s : ℝ, S ≤ |s| ∧ t = log |s| + b ∧
    ∃ i ∈ g c j, ‖X c i - (Z c + s • v c j)‖ ≤ R

omit [Fintype J] in
theorem strikes {V : Finset C} (hu : (V.card:ℝ) ≤ U) (hs : 0 < S) (hl : 0 ≤ L)
    (hn : ∀ c j, Narrow (X c) (v c j) R L r (g c j))
    (Z : C → E) (b : ℝ) (j : J) :
    Intervals {t | Strike g X v Z V S R b j t} (U*L) (r/S) := by
  let D := fun c ↦ {s : ℝ | ∃ i ∈ g c j, ‖X c i - (Z c + s • v c j)‖ ≤ R}
  have hc : ∀ c, Intervals (D c) L r := fun c ↦ hn c j (Z c)
  apply (log_cover (collect V hu hl hc) hs b).mono
  rintro t ⟨c,hc',s,hs',ht,hi⟩
  exact ⟨s,mem_iUnion₂.mpr ⟨c,hc',hi⟩,hs',ht⟩

/-- High frequency control and a narrow list bound the unconditioned
probability of a hit, including both signs and all coarse labels. -/
theorem hit [IsFiniteMeasure μ] (P : ∀ j, Modes μ a (W j) h H q)
    (hh : 0 < h) (hk : 0 < K) (hc : K * h ≤ H) (hr : K * h * r ≤ S)
    (hb : (∑ j, ∫ x, W j x ∂μ) ≤ B)
    {V : Finset C} (hu : (V.card:ℝ) ≤ U) (hs : 0 < S) (hl : 0 ≤ L)
    (hn : ∀ c j, Narrow (X c) (v c j) R L r (g c j))
    {Z : C → E} {b : ℝ} {T : Set Ω}
    (he : ∀ x ∈ T, ∃ j, 1 ≤ W j x ∧ Strike g X v Z V S R b j (a x)) :
    μ.real T ≤ cost (Fintype.card J) K B U L q := by
  have hu' := (Nat.cast_nonneg _).trans hu
  have hw : K * h * (r/S) ≤ 1 := by rw [← mul_div_assoc,div_le_one hs]; exact hr
  exact marked P hh hk hc hw (mul_nonneg hu' hl) hb (strikes hu hs hl hn Z b) he

lemma total_weight [IsProbabilityMeasure μ] (P : ∀ j, Modes μ a (W j) h H q)
    (hb : ∀ x, ∑ j, W j x ≤ B) : (∑ j, ∫ x, W j x ∂μ) ≤ B := by
  rw [← integral_finset_sum _ fun j _ ↦ (P j).weight]
  simpa using integral_mono (integrable_finset_sum univ fun j _ ↦ (P j).weight)
    (integrable_const B) hb

end Hit

end LocalTest.Masked.Radial
end
