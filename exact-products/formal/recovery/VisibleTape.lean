import ExactThinning
import ProductContraction

/-! ### EraseTape -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

open scoped Classical

variable {A : Type*} {m i j : ℕ} {B : Set (ℕ → Bool)} {s : ℕ → Bool}

def covered (m : ℕ) (B : Set (ℕ → Bool)) (s : ℕ → Bool) (j : ℕ) :=
  ∃ i ≤ j, j < i+m ∧ mark B (tailSeq i s)

lemma covered_first : covered m B s 0 ↔ 0 < m ∧ mark B s := by
  constructor
  · rintro ⟨i,hi,hj,hs⟩
    obtain rfl : i = 0 := by omega
    exact ⟨by omega,hs⟩
  exact fun h ↦ ⟨0,le_rfl,by omega,h.2⟩

lemma marked_at (h : mark B (tailSeq i s)) : s i = true := by
  simpa only [tailSeq, Nat.zero_add] using h.1

lemma covered_next :
    covered m B s (j+1) ↔ (j+1 < m ∧ mark B s) ∨ covered m B (tailSeq 1 s) j := by
  constructor
  · rintro ⟨_ | i,hi,hj,hs⟩
    · exact Or.inl ⟨by omega,hs⟩
    refine Or.inr ⟨i,by omega,by omega,?_⟩
    rwa [tail_add]
  rintro (⟨hj,hs⟩ | ⟨i,hi,hj,hs⟩)
  · exact ⟨0,by omega,by omega,hs⟩
  rw [tail_add] at hs
  exact ⟨i+1,by omega,by omega,hs⟩

lemma covered_event (m j : ℕ) (hB : MeasurableSet B) :
    MeasurableSet {s | covered m B s j} := by
  unfold covered
  simp only [setOf_exists]
  refine MeasurableSet.iUnion fun i ↦ ?_
  by_cases h : i ≤ j ∧ j < i+m
  · simp only [h.1,h.2,true_and]
    exact (measurable_tailSeq _) (mark_event hB)
  simp only [← and_assoc,h,false_and,setOf_false,MeasurableSet.empty]

def blank (a : A) (m : ℕ) (B : Set (ℕ → Bool)) (Q : (ℕ → Bool) × (ℕ → A)) (j : ℕ) :=
  if covered m B Q.1 j then a else Q.2 j

lemma blank_map [MeasurableSpace A] (a : A) (m : ℕ) (hB : MeasurableSet B) :
    Measurable (blank a m B) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  exact Measurable.ite (measurable_fst (covered_event m j hB))
    measurable_const ((measurable_pi_apply j).comp measurable_snd)

lemma mask_twice (a : A) (m : ℕ) (B : Set (ℕ → Bool)) (s : ℕ → Bool) (w : ℕ → A) :
    blank a m B (s,prepend (w 0) (blank a m B (tailSeq 1 s,tailSeq 1 w))) =
      blank a m B (s,w) := by
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    by_cases hc : covered m B (tailSeq 1 s) j
    · have h := covered_next.mpr (Or.inr hc)
      simp only [blank,if_pos h]
    simp only [blank,prepend,if_neg hc,tailSeq]

end FlagRecovery.Erasure
end

/-! ### EraseObserve -/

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


open scoped Classical

abbrev View (A : Type*) := (ℕ → Bool) × (ℕ → A)

def positions := sites K.width K.candidate

def showAt (B : Set (ℕ → Bool)) (w : ℕ → A) : View A :=
  (K.positions w, blank (K.u 0) K.len B (K.positions w,w))

def chosenLetter (a : A) : ℕ → A := if a = K.u 0 then K.u else K.v

lemma chosen_word {w : ℕ → A} (h : w ∈ K.candidate) :
    w ∈ begins K.len (K.chosenLetter (w 0)) := by
  rcases h.1 with h | h
  · simpa only [chosenLetter, if_pos (h _ K.length)] using h
  have he := (h _ K.length).trans_ne K.first.symm
  simpa only [chosenLetter,if_neg he] using h

lemma chosen_origin {w : ℕ → A} (h : K.positions w 0 = true) : w ∈ K.candidate :=
  entry (site_iff.mp h)

lemma unpublished {B : Set (ℕ → Bool)} {w : ℕ → A} (h : ¬mark B (K.positions w)) :
    (K.showAt B w).2 0 = w 0 := by
  have h0 : ¬covered K.len B (K.positions w) 0 := fun he ↦ h (covered_first.mp he).2
  exact if_neg h0

lemma unchanged {B : Set (ℕ → Bool)} {w : ℕ → A} (hw : mark B (K.positions w))
    {u : ℕ → A} (hu : u = K.u ∨ u = K.v) :
    K.showAt B (glue K.len u (tailSeq K.len w)) = K.showAt B w := by
  have hx := K.chosen_origin hw.1
  have hy := K.insert_word hu hx
  have he := K.same_candidate hy hx (glue_tail _ _ _)
  have hs : K.positions (glue K.len u (tailSeq K.len w)) = K.positions w := by
    funext j
    exact Bool.eq_iff_iff.mpr <| by simp only [positions,site_iff,he]
  unfold showAt
  rw [hs]
  refine Prod.ext rfl ?_
  funext j
  by_cases hj : j < K.len
  · have hc : covered K.len B (K.positions w) j :=
      ⟨0,by omega,by omega,hw⟩
    simp only [blank,if_pos hc]
  simp only [blank,glue,if_neg hj,tailSeq,Nat.sub_add_cancel (not_lt.mp hj)]

variable [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    {B : Set (ℕ → Bool)}

lemma positions_map : Measurable K.positions := sites_measurable K.local_test.measurable

lemma show_map (hB : MeasurableSet B) : Measurable (K.showAt B) :=
  K.positions_map.prodMk ((blank_map _ _ hB).comp (K.positions_map.prodMk measurable_id))

end Kit

end FlagRecovery.Erasure
end

/-! ### EraseDelete -/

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


open scoped Classical

variable {B : Set (ℕ → Bool)}

def delete (B : Set (ℕ → Bool)) (r : View A × A) : View A :=
  (tailSeq 1 r.1.1,fun j ↦ if j+1 < K.len ∧ mark B r.1.1 then
    K.chosenLetter r.2 (j+1) else r.1.2 (j+1))

lemma positions_tail (w : ℕ → A) : K.positions (tailSeq 1 w) = tailSeq 1 (K.positions w) :=
  sites_move w

lemma first_clear {w : ℕ → A} (hw : mark B (K.positions w))
    {j : ℕ} (hj : j+1 < K.len) : ¬covered K.len B (tailSeq 1 (K.positions w)) j := by
  rintro ⟨i,hi,_,ha⟩
  have hc : K.positions w (i+1) = true := marked_at ha
  have hg := K.gap
  exact K.rigid (K.chosen_origin hw.1) (i+1) (by omega) (by omega) (entry (site_iff.mp hc))

lemma delete_ok (B : Set (ℕ → Bool)) (w : ℕ → A) :
    K.showAt B (tailSeq 1 w) = K.delete B (K.showAt B w,w 0) := by
  refine Prod.ext (K.positions_tail w) ?_
  change blank _ _ _ (K.positions (tailSeq 1 w),tailSeq 1 w) = _
  rw [K.positions_tail]
  funext j
  by_cases h : j+1 < K.len ∧ mark B (K.positions w)
  · have hu := K.chosen_word (K.chosen_origin h.2.1) (j+1) h.1
    simp only [blank,delete,showAt,if_pos h,if_neg (K.first_clear h.2 h.1)]
    exact hu
  simp only [delete,showAt,blank,covered_next,h,false_or,if_false]
  rfl

lemma delete_map [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    (hB : MeasurableSet B) : Measurable (K.delete B) := by
  refine Measurable.prodMk ((measurable_tailSeq 1).comp measurable_fst.fst) ?_
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have hm : MeasurableSet {r : View A × A | j+1 < K.len ∧ mark B r.1.1} := by
    by_cases hj : j+1 < K.len
    · simp only [hj,true_and]
      exact measurable_fst.fst (mark_event hB)
    simp [hj]
  exact Measurable.ite hm ((measurable_of_countable (fun a ↦ K.chosenLetter a (j+1))).comp
    measurable_snd) ((measurable_pi_apply (j+1)).comp measurable_fst.snd)

end Kit

end FlagRecovery.Erasure
end

/-! ### EraseInsert -/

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


open scoped Classical

def clear (s : ℕ → Bool) := ∀ i, i+1 < K.width → s i ≠ true

def add_test (r : View A × A) :=
  K.clear r.1.1 ∧ prepend r.2 r.1.2 ∈ K.candidate

def extended (r : View A × A) := prepend (decide (K.add_test r)) r.1.1

def reinsert (B : Set (ℕ → Bool)) (r : View A × A) : View A :=
  (K.extended r, blank (K.u 0) K.len B (K.extended r,prepend r.2 r.1.2))

lemma clear_word {w : ℕ → A} (h : K.clear (K.positions w)) (B : Set (ℕ → Bool))
    {i : ℕ} (hi : i+1 < K.width) : (K.showAt B w).2 i = w i := by
  have hc : ¬ covered K.len B (K.positions w) i := by
    rintro ⟨j,hj,_,hm⟩
    exact h j (by omega) (marked_at hm)
  exact if_neg hc

lemma possible {w : ℕ → A} (B : Set (ℕ → Bool))
    (h : K.clear (K.positions (tailSeq 1 w))) :
    prepend (w 0) (K.showAt B (tailSeq 1 w)).2 ∈ K.candidate ↔ w ∈ K.candidate := by
  apply K.local_test
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact K.clear_word h B hi

lemma check_ok (B : Set (ℕ → Bool)) {w : ℕ → A}
    (h : gaps K.width (hits K.candidate w)) :
    K.add_test (K.showAt B (tailSeq 1 w), w 0) ↔ K.positions w 0 = true := by
  change (K.clear (K.positions (tailSeq 1 w)) ∧ _ ∈ K.candidate) ↔ _
  have hc : K.clear (K.positions (tailSeq 1 w)) ↔
      ∀ j, 0 < j → j < 0 + K.width → j ∉ chosen K.width (hits K.candidate w) := by
    rw [K.positions_tail]
    constructor
    · intro hs j hj hu
      obtain _ | i := j
      · omega
      exact fun he ↦ hs i (by omega) (site_iff.mpr he)
    intro hs i hi he
    exact hs (i+1) (by omega) (by omega) (site_iff.mp he)
  unfold positions at *
  rw [site_iff,rule h 0]
  exact ⟨fun ⟨hx,hy⟩ ↦ ⟨(K.possible B hx).mp hy,hc.mp hx⟩,
    fun ⟨hx,hy⟩ ↦ ⟨hc.mpr hy,(K.possible B (hc.mpr hy)).mpr hx⟩⟩

lemma reinsert_ok (B : Set (ℕ → Bool)) {w : ℕ → A}
    (h : gaps K.width (hits K.candidate w)) :
    K.showAt B w = K.reinsert B (K.showAt B (tailSeq 1 w),w 0) := by
  have he : K.extended (K.showAt B (tailSeq 1 w),w 0) = K.positions w := by
    funext i
    cases i with
    | zero =>
      apply Bool.eq_iff_iff.mpr
      exact decide_eq_true_iff.trans (K.check_ok B h)
    | succ i => exact congrFun (K.positions_tail w) i
  unfold reinsert
  rw [he]
  refine Prod.ext rfl ?_
  simp only [showAt,K.positions_tail,mask_twice]

end Kit

end FlagRecovery.Erasure
end

/-! ### EraseRecord -/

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


open ProbabilityTheory
open scoped ProbabilityTheory Classical

lemma clear_measurable : MeasurableSet {s | K.clear s} := by
  unfold clear
  simp only [setOf_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  refine MeasurableSet.iInter fun _ : i+1 < K.width ↦ ?_
  exact (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).compl

variable [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
  {p : Measure A} [IsProbabilityMeasure p] {B : Set (ℕ → Bool)}

lemma test_map : MeasurableSet {r | K.add_test r} :=
  (measurable_fst.fst K.clear_measurable).inter
    ((measurable_prepend.comp (measurable_snd.prodMk measurable_fst.snd))
      K.local_test.measurable)

lemma extended_map : Measurable K.extended := by
  have he : (fun r ↦ decide (K.add_test r)) =
      fun r ↦ if K.add_test r then true else false := by
    funext r
    by_cases hs : K.add_test r <;> simp [hs]
  have hm : Measurable (fun r ↦ decide (K.add_test r)) := by
    rw [he]
    exact Measurable.ite K.test_map measurable_const measurable_const
  exact measurable_prepend.comp (hm.prodMk measurable_fst.fst)

lemma reinsert_map (hB : MeasurableSet B) : Measurable (K.reinsert B) :=
  K.extended_map.prodMk <| (blank_map _ _ hB).comp <|
    K.extended_map.prodMk (measurable_prepend.comp (measurable_snd.prodMk measurable_fst.snd))

/-- The full record is a function of the one-sided iid tape. Given
the current letter it moves both ways with the ordinary shift. -/
def record (hp : ∀ a, 0 < p {a}) (hB : MeasurableSet B) :
    Record (iid p) (K.showAt B) (tailSeq 1) (fun w ↦ w 0) where
  observable := K.show_map hB
  shift := measurable_tailSeq _
  letter := measurable_pi_apply _
  fresh := by
    have hv := K.show_map hB
    refine ⟨Kernel.const _ p,inferInstance,hv,?_⟩
    have hκ : (Kernel.const (View A) p).comap (K.showAt B) hv = Kernel.const _ p := by
      ext w s
      rfl
    rw [hκ,Measure.compProd_const,PairCost.peel]
  push := K.reinsert B
  map_push := K.reinsert_map hB
  forward := (K.regular hp).mono fun _ h ↦ K.reinsert_ok B h
  pull := K.delete B
  map_pull := K.delete_map hB
  backward := ae_of_all _ (K.delete_ok B)

end Kit

end FlagRecovery.Erasure
end
