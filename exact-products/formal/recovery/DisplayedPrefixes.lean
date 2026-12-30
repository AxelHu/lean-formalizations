import FairLetters
import VisibleTape

/-! ### ErasePast -/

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


variable {B : Set (ℕ → Bool)}

lemma tail_position (w : ℕ → A) (i : ℕ) :
    K.positions (tailSeq i w) = tailSeq i (K.positions w) := sites_tail w i

lemma past_clear {w : ℕ → A} {n : ℕ} (h : mark B (tailSeq n (K.positions w)))
    (hn : n < K.width) {i : ℕ} (hi : i < n) :
    (K.showAt B w).2 i = w i := by
  suffices ¬covered K.len B (K.positions w) i from if_neg this
  rintro ⟨j,hj,_,hm⟩
  have hs := site_iff.mp (marked_at h)
  have ht := site_iff.mp (marked_at hm)
  obtain ⟨k,hk⟩ := eventually_atTop.1 hs
  obtain ⟨l,hl⟩ := eventually_atTop.1 ht
  exact (hl (k+l+1) (by omega)).2 n (by omega) (by omega) (hk _ (by omega))

def after (B : Set (ℕ → Bool)) (n : ℕ) (u : ℕ → A) :=
  {y : View A | mark B (tailSeq n y.1) ∧ y.2 ∈ begins n u}

lemma after_preimage {n : ℕ} (hn : n < K.width) (u : ℕ → A) (B : Set (ℕ → Bool)) :
    K.showAt B ⁻¹' after B n u = begins n u ∩
      tailSeq n ⁻¹' hidden K.width K.candidate B := by
  ext w
  change (mark B (tailSeq n (K.positions w)) ∧ (K.showAt B w).2 ∈ begins n u) ↔
    w ∈ begins n u ∧ mark B (K.positions (tailSeq n w))
  rw [K.tail_position]
  refine Iff.trans ?_ and_comm
  exact and_congr_right fun hw ↦ begins_reads n u _ _ fun _ hi ↦ K.past_clear hw hn hi

variable [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]

lemma after_event (hB : MeasurableSet B) (n : ℕ) (u : ℕ → A) :
    MeasurableSet (after B n u) :=
  ((measurable_tailSeq n).comp measurable_fst (mark_event hB)).inter
    (measurable_snd (begins_reads _ _).measurable)

lemma after_prob {n : ℕ} (hn : n < K.width) (u : ℕ → A)
    (p : Measure A) [IsProbabilityMeasure p] (hB : MeasurableSet B) :
    (iid p).map (K.showAt B) (after B n u) =
      iid p (begins n u) * iid p (hidden K.width K.candidate B) := by
  rw [Measure.map_apply (K.show_map hB) (after_event hB n u),K.after_preimage hn,
    factor p (begins_reads n u) (hidden_event K.local_test.measurable hB)]

end Kit

end FlagRecovery.Erasure
end

/-! ### EraseLift -/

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


lemma gaps_prepend {w : ℕ → A} (a : A)
    (hw : gaps K.width (hits K.candidate w)) :
    gaps K.width (hits K.candidate (prepend a w)) := by
  intro i
  obtain ⟨k,hk,h⟩ := hw i
  refine ⟨k+1,by omega,?_⟩
  intro j hj hu
  obtain _ | j := j
  · omega
  exact h j (by omega) (by omega)

lemma glue_succ (n : ℕ) (u w : ℕ → A) :
    glue (n+1) u w = prepend (u 0) (glue n (tailSeq 1 u) w) := by
  funext i
  cases i with
  | zero => simp [glue,prepend]
  | succ i =>
    simp only [glue,prepend,tailSeq,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]

lemma gaps_prefix {w : ℕ → A} (hw : gaps K.width (hits K.candidate w))
    (n : ℕ) (u : ℕ → A) : gaps K.width (hits K.candidate (glue n u w)) := by
  induction n generalizing u with
  | zero =>
    have h : glue 0 u w = w := by funext i; simp [glue]
    rwa [h]
  | succ n ih =>
    rw [glue_succ]
    exact K.gaps_prepend _ (ih _)

variable [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]

lemma prefix_update {B : Set (ℕ → Bool)} (hB : MeasurableSet B)
    (n : ℕ) (u : ℕ → A) :
    ∃ f : View A → View A, Measurable f ∧ ∀ w, gaps K.width (hits K.candidate w) →
      K.showAt B (glue n u w) = f (K.showAt B w) := by
  induction n generalizing u with
  | zero =>
    refine ⟨id,measurable_id,fun w _ ↦ ?_⟩
    have h : glue 0 u w = w := by funext i; simp [glue]
    rw [h]; rfl
  | succ n ih =>
    obtain ⟨f,hf,he⟩ := ih (tailSeq 1 u)
    refine ⟨fun y ↦ K.reinsert B (f y,u 0),
      (K.reinsert_map hB).comp (hf.prodMk measurable_const),fun w hw ↦ ?_⟩
    have hd := K.gaps_prepend (u 0) (K.gaps_prefix hw n (tailSeq 1 u))
    rw [glue_succ,K.reinsert_ok B hd]
    exact congrArg (fun y ↦ K.reinsert B (y,u 0)) (he w hw)

end Kit

end FlagRecovery.Erasure
end

/-! ### EraseFuture -/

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
    {n : ℕ} {v : ℕ → A}

theorem prefix_fair (hp : ∀ a, 0 < p {a}) (he : K.equal_mass p) (hB : MeasurableSet B)
    (hn : n < K.width) (u : ℕ → A) (hv : v = K.u ∨ v = K.v) :
    Share (iid p) (K.showAt B) (after B n u)
      (begins n u ∩ tailSeq n ⁻¹' begins K.len v) (2:ℝ≥0∞)⁻¹ := by
  intro D hD
  obtain ⟨f,hf,hF⟩ := K.prefix_update hB n u
  let E := markedView (A := A) B ∩ f ⁻¹' D
  have hm : MeasurableSet E := (view_event hB).inter (hf hD)
  have hb : MeasurableSet (begins K.len v) := (begins_reads _ _).measurable
  have h₀ : iid p (K.showAt B ⁻¹' (after B n u ∩ D)) =
      iid p (begins n u) * iid p (K.showAt B ⁻¹' E) := by
    rw [preimage_inter, K.after_preimage hn,inter_assoc,
      prefix_split p _ _ (((measurable_tailSeq _)
        (hidden_event K.local_test.measurable hB)).inter (K.show_map hB hD))]
    congr 1
    apply measure_congr
    rw [eventuallyEq_set]
    filter_upwards [K.regular hp] with w hw
    simp only [mem_preimage,mem_inter_iff,glue_tail,hF w hw]
    rfl
  have h₁ : iid p ((begins n u ∩ tailSeq n ⁻¹' begins K.len v) ∩ K.showAt B ⁻¹' D) =
      iid p (begins n u) * iid p (begins K.len v ∩ K.showAt B ⁻¹' (f ⁻¹' D)) := by
    rw [inter_assoc,prefix_split p _ _ (((measurable_tailSeq _) hb).inter (K.show_map hB hD))]
    congr 1
    apply measure_congr
    rw [eventuallyEq_set]
    filter_upwards [K.regular hp] with w hw
    simp only [mem_preimage,mem_inter_iff,glue_tail,hF w hw]
  rw [h₀,h₁,mul_left_comm,← K.half he hB hm inter_subset_left hv]
  exact mul_le_mul_right (measure_mono (inter_subset_inter_right _
    (preimage_mono inter_subset_right))) _

end Kit

end FlagRecovery.Erasure
end

/-! ### EraseSeparate -/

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


variable {B : Set (ℕ → Bool)} {n m : ℕ} {u v w : ℕ → A}

lemma early_conflict (h : K.showAt B w ∈ after B n u)
    (h' : K.showAt B w ∈ after B m v) (hn : n < m) (hm : m < K.width) : False := by
  have hs := site_iff.mp (marked_at h.1)
  have ht := site_iff.mp (marked_at h'.1)
  obtain ⟨k,hk⟩ := eventually_atTop.1 hs
  obtain ⟨l,hl⟩ := eventually_atTop.1 ht
  exact (hk (k+l+1) (by omega)).2 m hn (by omega) (hl _ (by omega))

lemma unique_prefix (hn : n < K.width) (hm : m < K.width)
    (h : K.showAt B w ∈ after B n u) (h' : K.showAt B w ∈ after B m v) :
    n = m ∧ ∀ i < n, u i = v i := by
  have he : n = m := le_antisymm
    (le_of_not_gt fun ht ↦ K.early_conflict h' h ht hn)
    (le_of_not_gt fun ht ↦ K.early_conflict h h' ht hm)
  subst m
  exact ⟨rfl,fun i hi ↦ (h.2 i hi).symm.trans (h'.2 i hi)⟩

variable {Z : Type*}

/-- The two possible words following this prefix put the targets in two
measurable pieces. The lower cost must hold in either order. -/
def pays [MeasurableSpace Z] (g : (ℕ → A) → Z) (c : Z × Z → ℝ≥0∞)
    (n : ℕ) (u : ℕ → A) (d : ℝ≥0∞) :=
  d = 0 ∨ ∃ S T : Set Z, MeasurableSet S ∧ MeasurableSet T ∧ Disjoint S T ∧
    begins n u ∩ tailSeq n ⁻¹' begins K.len K.u ⊆ g ⁻¹' S ∧
    begins n u ∩ tailSeq n ⁻¹' begins K.len K.v ⊆ g ⁻¹' T ∧
    ∀ x ∈ S, ∀ y ∈ T, d ≤ c (x,y) ∧ d ≤ c (y,x)

end Kit

end FlagRecovery.Erasure
end
