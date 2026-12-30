import ProductContraction
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import VisibleTape

/-! ### EraseCondition -/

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

/-- A lower bound on the probability of E on every visible part
of the event B. The two events need not be independent globally. -/
def Share (μ : Measure Ω) (v : Ω → Y) (B : Set Y) (E : Set Ω) (q : ℝ≥0∞) :=
  ∀ D, MeasurableSet D → q * μ (v ⁻¹' (B ∩ D)) ≤ μ (E ∩ v ⁻¹' D)

theorem Share.posterior_lower [StandardBorelSpace Z] [Nonempty Z]
    (h : Share μ v B E q) (hv : Measurable v) (hg : Measurable g)
    (hb : MeasurableSet B) (hs : MeasurableSet S)
    (he : E ⊆ g ⁻¹' S) :
    ∀ᵐ y ∂μ.map v, y ∈ B → q ≤ posterior μ v g y S := by
  haveI := Measure.isProbabilityMeasure_map hv.aemeasurable (μ := μ)
  have hk : B.indicator (fun _ ↦ q) ≤ᵐ[μ.map v] fun y ↦ posterior μ v g y S := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_const.indicator hb)
    intro D hd _
    rw [setLIntegral_indicator hb,setLIntegral_const,Measure.map_apply hv (hb.inter hd),
      ← Measure.compProd_apply_prod hd hs, ← joint_posterior hg,
      Measure.map_apply (hv.prodMk hg) (hd.prod hs)]
    exact (h D hd).trans <| measure_mono fun _ hx ↦ ⟨hx.2,he hx.1⟩
  filter_upwards [hk] with y hy hb'
  simpa only [indicator_of_mem hb'] using hy

theorem Share.actual [StandardBorelSpace Z] [Nonempty Z]
    (h : Share μ v B E q) (hv : Measurable v) (hg : Measurable g)
    (hb : MeasurableSet B) (hs : MeasurableSet S) (he : E ⊆ g ⁻¹' S) :
    ∀ᵐ w ∂μ, v w ∈ B → q ≤ posterior μ v g (v w) S :=
  ae_of_ae_map hv.aemeasurable (h.posterior_lower hv hg hb hs he)

end FlagRecovery.Erasure
end

/-! ### EraseSymmetry -/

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


variable [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]

lemma prefix_split (p : Measure A) [IsProbabilityMeasure p] (l : ℕ) (u : ℕ → A)
    {E : Set (ℕ → A)} (hE : MeasurableSet E) :
    iid p (begins l u ∩ E) = iid p (begins l u) * iid p (glue l u ⁻¹' E) := by
  rw [← factor p (begins_reads _ _) (glue_map _ _ hE)]
  congr 1
  ext w
  exact and_congr_right fun h ↦ by
    change w ∈ E ↔ glue l u (tailSeq l w) ∈ E
    rw [restore h]

omit [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A] in
lemma same_sections (B : Set (ℕ → Bool)) (D : Set (View A))
    (h : ∀ y ∈ D, mark B y.1) :
    glue K.len K.u ⁻¹' (K.showAt B ⁻¹' D) = glue K.len K.v ⁻¹' (K.showAt B ⁻¹' D) := by
  have H (v w x) (hv : v = K.u ∨ v = K.v)
      (hx : K.showAt B (glue K.len w x) ∈ D) : K.showAt B (glue K.len v x) ∈ D := by
    have hh : mark B (K.positions (glue K.len w x)) := h _ hx
    have he := K.unchanged hh hv
    rw [glue_tail] at he
    exact he.symm ▸ hx
  exact Set.ext fun x ↦ ⟨H K.v K.u x (Or.inr rfl),H K.u K.v x (Or.inl rfl)⟩

variable {p : Measure A} [IsProbabilityMeasure p] {B : Set (ℕ → Bool)}

def equal_mass (p : Measure A) [IsProbabilityMeasure p] :=
  iid p (begins K.len K.u) = iid p (begins K.len K.v)

/-- Equal probabilities persist on every measurable part of the public
record with a hidden start at zero. -/
lemma symmetry (he : K.equal_mass p) (hB : MeasurableSet B)
    {D : Set (View A)} (hD : MeasurableSet D) (hd : ∀ y ∈ D, mark B y.1) :
    iid p (begins K.len K.u ∩ K.showAt B ⁻¹' D) =
      iid p (begins K.len K.v ∩ K.showAt B ⁻¹' D) := by
  rw [prefix_split p _ _ (K.show_map hB hD),prefix_split p _ _ (K.show_map hB hD),
    K.same_sections B D hd,show iid p (begins K.len K.u) = _ from he]

end Kit

end FlagRecovery.Erasure
end

/-! ### EraseFair -/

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


lemma incompatible : Disjoint (begins K.len K.u) (begins K.len K.v) :=
  disjoint_left.mpr fun _ hx hy ↦ K.first ((hx _ K.length).symm.trans (hy _ K.length))

def markedView (B : Set (ℕ → Bool)) := {y : View A | mark B y.1}

lemma marked_origin {B : Set (ℕ → Bool)} {w : ℕ → A}
    (hw : K.showAt B w ∈ markedView B) : w ∈ K.candidate := K.chosen_origin hw.1

variable [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {B : Set (ℕ → Bool)}

omit [Finite A] [MeasurableSingletonClass A] in
lemma view_event (hB : MeasurableSet B) :
    MeasurableSet (markedView (A := A) B) := measurable_fst (mark_event hB)

lemma half (he : K.equal_mass p) (hB : MeasurableSet B)
    {D : Set (View A)} (hD : MeasurableSet D) (hd : D ⊆ markedView B)
    {v : ℕ → A} (hv : v = K.u ∨ v = K.v) :
    iid p (begins K.len v ∩ K.showAt B ⁻¹' D) =
      (2 : ℝ≥0∞)⁻¹ * iid p (K.showAt B ⁻¹' D) := by
  let E := K.showAt B ⁻¹' D
  have hu : (begins K.len K.u ∩ E) ∪ (begins K.len K.v ∩ E) = E := by
    rw [← union_inter_distrib_right]
    exact inter_eq_right.mpr fun _ hx ↦ (K.marked_origin (hd hx)).1
  have hd' : Disjoint (begins K.len K.u ∩ E) (begins K.len K.v ∩ E) :=
    K.incompatible.mono inter_subset_left inter_subset_left
  have ht := measure_union (μ := iid p) hd'
    ((begins_reads _ _).measurable.inter (K.show_map hB hD))
  have hs := K.symmetry he hB hD (fun y hy ↦ hd hy)
  change iid p (begins K.len K.u ∩ E) = iid p (begins K.len K.v ∩ E) at hs
  change iid p (begins K.len v ∩ E) = _ * iid p E
  rw [hu,hs,← two_mul] at ht
  rw [ht,← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by finiteness),one_mul]
  rcases hv with rfl | rfl
  · exact hs
  rfl

theorem fair (he : K.equal_mass p) (hB : MeasurableSet B)
    {v : ℕ → A} (hv : v = K.u ∨ v = K.v) :
    Share (iid p) (K.showAt B) (markedView B) (begins K.len v) (2:ℝ≥0∞)⁻¹ := by
  intro D hD
  rw [← K.half he hB ((view_event hB).inter hD) inter_subset_left hv]
  exact measure_mono (inter_subset_inter_right _ (preimage_mono inter_subset_right))

end Kit

end FlagRecovery.Erasure
end

/-! ### EraseSignals -/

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


variable [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {B : Set (ℕ → Bool)}

open scoped Classical

lemma signals [Nonempty A] (he : K.equal_mass p) (hB : MeasurableSet B) :
    ∀ᵐ w ∂iid p,
      (if K.showAt B w ∈ markedView B then (2:ℝ≥0∞)⁻¹ else 1) ≤
        posterior (iid p) (K.showAt B) (fun x ↦ x 0) (K.showAt B w) {w 0} := by
  have hs (u) (hu : u = K.u ∨ u = K.v) :=
    (K.fair he hB hu).actual (K.show_map hB) (measurable_pi_apply 0)
      (view_event hB) (measurableSet_singleton (u 0)) (fun _ hw ↦ hw _ K.length)
  let visible := fun a ↦ {y : View A | y ∉ markedView B ∧ y.2 0 = a}
  have hm (a) : MeasurableSet (visible a) :=
    (view_event hB).compl.inter
      (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_snd) measurable_const)
  have ha (a) : Share (iid p) (K.showAt B) (visible a) {w | w 0 = a} 1 := by
    intro D _
    rw [one_mul]
    apply measure_mono
    intro w hw
    exact ⟨(K.unpublished hw.1.1).symm.trans hw.1.2,hw.2⟩
  have hv := ae_all_iff.mpr fun a ↦
    (ha a).actual (K.show_map hB) (measurable_pi_apply 0)
      (hm a) (measurableSet_singleton a) (fun _ h ↦ h)
  filter_upwards [hs K.u (Or.inl rfl),hs K.v (Or.inr rfl),hv] with w hx hy h
  split_ifs with hw
  · rcases (K.marked_origin hw).1 with hu | hu
    · rw [hu _ K.length]
      exact hx hw
    rw [hu _ K.length]
    exact hy hw
  exact h (w 0) ⟨hw,K.unpublished hw⟩

end Kit

end FlagRecovery.Erasure
end
