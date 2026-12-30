import Mathlib.Order.Filter.Finite
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Real.Basic
import ProductRates

/-! ### EraseRule -/

noncomputable section

open Set Filter
open scoped Topology

namespace FlagRecovery.Erasure

open scoped Classical

variable {b : ℕ} {C C' : Set ℕ}

/-- Right-to-left interval selection. The approximating decisions start
from the empty set. A gap in the candidates makes the decisions to its
left stabilize. -/
def ballot (b : ℕ) (C : Set ℕ) : ℕ → Set ℕ
  | 0 => ∅
  | n+1 => {i | i ∈ C ∧ ∀ j, i < j → j < i+b → j ∉ ballot b C n}

def chosen (b : ℕ) (C : Set ℕ) := {i | ∀ᶠ n in atTop, i ∈ ballot b C n}

def gaps (b : ℕ) (C : Set ℕ) :=
  ∀ i, ∃ k ≥ i, ∀ j, k ≤ j → j < k+b → j ∉ C

def settled (b : ℕ) (C : Set ℕ) (i : ℕ) :=
  ∀ᶠ n in atTop, (i ∈ ballot b C n ↔ i ∈ chosen b C)

lemma entry {i : ℕ} (h : i ∈ chosen b C) : i ∈ C := by
  obtain ⟨n,hn⟩ := (eventually_atTop.1 h)
  exact (hn (n+1) n.le_succ).1

lemma settled_of {i : ℕ} {P : Prop} (h : ∀ᶠ n in atTop, i ∈ ballot b C n ↔ P) :
    settled b C i := by
  have he : i ∈ chosen b C ↔ P := by
    constructor
    · intro hi
      obtain ⟨n,hn,ht⟩ := (h.and hi).exists
      exact hn.mp ht
    · exact fun hp ↦ h.mono fun _ hn ↦ hn.mpr hp
  unfold settled
  simp only [he]
  exact h

lemma right_decisions {i : ℕ}
    (h : ∀ j, i < j → j < i+b → settled b C j) :
    ∀ᶠ n in atTop, i ∈ ballot b C n ↔
      i ∈ C ∧ ∀ j, i < j → j < i+b → j ∉ chosen b C := by
  have ha : ∀ᶠ n in atTop, ∀ j ∈ Finset.Ioo i (i+b),
      (j ∈ ballot b C n ↔ j ∈ chosen b C) := by
    exact (eventually_all_finset _).mpr fun j hj ↦
      h j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2
  obtain ⟨m,hm⟩ := eventually_atTop.1 ha
  refine eventually_atTop.2 ⟨m+1,fun n hn ↦ ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    change (_ ∧ _) ↔ _
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦
      imp_congr_right fun hl ↦ imp_congr_right fun hu ↦ ?_
    exact not_congr (hm n (by omega) j (Finset.mem_Ioo.mpr ⟨hl,hu⟩))

lemma gaps.stable (hc : gaps b C) (i : ℕ) : settled b C i := by
  obtain ⟨k,hk,h⟩ := hc i
  suffices ∀ n j, j < k+b → k ≤ j+n → settled b C j by
    by_cases hi : i < k+b
    · exact this k i hi (by omega)
    have hb : b = 0 := by omega
    apply settled_of (P := i ∈ C)
    filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨fun hh ↦ hh.1, fun hh ↦ ⟨hh,fun j hj hu ↦ by omega⟩⟩
  intro n
  induction n with
  | zero =>
    intro j hj hu
    have he := h j (by omega) hj
    exact settled_of (P := False) <| Eventually.of_forall fun n ↦ by
      cases n <;> simp [ballot,he]
  | succ n ih =>
    intro j hj hu
    by_cases hk' : k ≤ j
    · have he := h j hk' hj
      exact settled_of (P := False) <| Eventually.of_forall fun n ↦ by
        cases n <;> simp [ballot,he]
    exact settled_of <| right_decisions fun r hr hr' ↦ ih r (by omega) (by omega)

lemma rule (h : gaps b C) (i : ℕ) :
    i ∈ chosen b C ↔ i ∈ C ∧ ∀ j, i < j → j < i+b → j ∉ chosen b C := by
  obtain ⟨n,hn,hr⟩ := ((h.stable i).and
    (right_decisions (i := i) fun j _ _ ↦ h.stable j)).exists
  exact hn.symm.trans hr

end FlagRecovery.Erasure
end

/-! ### EraseOrder -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

variable {b : ℕ} {C C' : Set ℕ}

/-- No decision uses sites to its left. -/
lemma suffix {k : ℕ} (h : ∀ i ≥ k, i ∈ C ↔ i ∈ C') (i : ℕ) (hi : k ≤ i) :
    i ∈ chosen b C ↔ i ∈ chosen b C' := by
  have he (n : ℕ) : ∀ j ≥ k, j ∈ ballot b C n ↔ j ∈ ballot b C' n := by
    induction n with
    | zero => simp [ballot]
    | succ n ih =>
      intro j hj
      change (_ ∧ _) ↔ (_ ∧ _)
      refine and_congr (h _ hj) (forall_congr' fun r ↦
        imp_congr_right fun hr ↦ imp_congr_right fun _ ↦ ?_)
      exact not_congr (ih r (by omega))
  exact eventually_congr <| Eventually.of_forall fun n ↦ he n i hi

lemma chosen_move (h : ∀ j, j ∈ C' ↔ j+1 ∈ C) (i : ℕ) :
    i ∈ chosen b C' ↔ i+1 ∈ chosen b C := by
  have he (n : ℕ) : ∀ j, j ∈ ballot b C' n ↔ j+1 ∈ ballot b C n := by
    induction n with
    | zero => simp [ballot]
    | succ n ih =>
      intro j
      change (_ ∧ _) ↔ (_ ∧ _)
      refine and_congr (h _) ⟨?_,?_⟩
      · intro a k hk hu
        obtain _ | k := k
        · omega
        exact mt (ih k).mpr (a k (by omega) (by omega))
      intro a k hk hu
      exact mt (ih k).mp (a (k+1) (by omega) (by omega))
  exact eventually_congr <| Eventually.of_forall fun n ↦ he n i

lemma sparse (hc : gaps b C) {i j : ℕ} (hi : i ∈ chosen b C)
    (hj : j ∈ chosen b C) (hlt : i < j) : i+b ≤ j :=
  le_of_not_gt fun h ↦ ((rule hc _).mp hi).2 j hlt h hj

lemma blocked (hc : gaps b C) (hb : 0 < b) {i} (hi : i ∈ C) :
    ∃ j, i ≤ j ∧ j < i+b ∧ j ∈ chosen b C := by
  by_contra! h
  exact h i le_rfl (by omega) <| (rule hc _).mpr
    ⟨hi,fun j hj hu ↦ h j hj.le hu⟩

/-- Changes at earlier candidates cannot propagate past a selected start
if each affected earlier interval contains that start. -/
lemma exchange {k : ℕ} (hc : gaps b C) (hc' : gaps b C')
    (he : ∀ i, k ≤ i ∨ i+b ≤ k → (i ∈ C ↔ i ∈ C')) (hk : k ∈ chosen b C) :
    chosen b C = chosen b C' := by
  have hr := suffix (b := b) (k := k) (C := C) (C' := C')
    (fun i hi ↦ he i (Or.inl hi))
  have hk' := (hr _ le_rfl).mp hk
  suffices ∀ n i, k ≤ i+n → (i ∈ chosen b C ↔ i ∈ chosen b C') by
    exact Set.ext fun i ↦ this k i (by omega)
  intro n
  induction n with
  | zero => exact fun i h ↦ hr i (by omega)
  | succ n ih =>
    intro i hi
    by_cases ha : k ≤ i
    · exact hr _ ha
    by_cases hb : i+b ≤ k
    · rw [rule hc i, rule hc' i]
      refine and_congr (he i (Or.inr hb)) (forall_congr' fun j ↦
        imp_congr_right fun hj ↦ imp_congr_right fun _ ↦ ?_)
      exact not_congr (ih j (by omega))
    have hx (h : i ∈ chosen b C) := hb (sparse hc h hk (by omega))
    have hy (h : i ∈ chosen b C') := hb (sparse hc' h hk' (by omega))
    exact iff_of_false hx hy

end FlagRecovery.Erasure
end

/-! ### ErasePositions -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open FlagRecovery.Decoder

variable {Ω A : Type*} [MeasurableSpace Ω]
    {b : ℕ} {C : Ω → Set ℕ}

open scoped Classical

lemma ballot_event (h : ∀ i, MeasurableSet {w | i ∈ C w}) (n i : ℕ) :
    MeasurableSet {w | i ∈ ballot b (C w) n} := by
  induction n generalizing i with
  | zero => simp [ballot]
  | succ n ih =>
    change MeasurableSet ({w | i ∈ C w} ∩
      {w | ∀ j, i < j → j < i + b → j ∉ ballot b (C w) n})
    apply (h i).inter
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ (ih j).compl

lemma chosen_event (h : ∀ i, MeasurableSet {w | i ∈ C w}) (i : ℕ) :
    MeasurableSet {w | i ∈ chosen b (C w)} := by
  change MeasurableSet {w | ∀ᶠ n in atTop, i ∈ ballot b (C w) n}
  simp only [eventually_atTop,setOf_exists,setOf_forall]
  refine MeasurableSet.iUnion fun k ↦ ?_
  refine MeasurableSet.iInter fun n ↦ ?_
  exact MeasurableSet.iInter fun _ : k ≤ n ↦ ballot_event h n i

def hits (P : Set (ℕ → A)) (w : ℕ → A) :=
  {i | tailSeq i w ∈ P}

def sites (b : ℕ) (P : Set (ℕ → A)) (w : ℕ → A) (i : ℕ) : Bool :=
  decide (i ∈ chosen b (hits P w))

variable {P : Set (ℕ → A)}

@[simp] lemma site_iff {w : ℕ → A} {i : ℕ} :
    sites b P w i = true ↔ i ∈ chosen b (hits P w) := by
  simp [sites]

variable [MeasurableSpace A]

lemma hits_measurable (hP : MeasurableSet P) (i : ℕ) :
    MeasurableSet {w | i ∈ hits P w} := (measurable_tailSeq i) hP

lemma sites_measurable (hP : MeasurableSet P) :
    Measurable (sites b P) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have he : (fun x ↦ sites b P x i) =
      fun x ↦ if i ∈ chosen b (hits P x) then true else false := by
    funext x
    by_cases hs : i ∈ chosen b (hits P x) <;> simp [sites,hs]
  rw [he]
  exact Measurable.ite (chosen_event (b := b) (hits_measurable hP) i)
    measurable_const measurable_const

omit [MeasurableSpace A] in

lemma tail_add (w : ℕ → A) (i j : ℕ) : tailSeq i (tailSeq j w) = tailSeq (i+j) w := by
  ext k
  simp [tailSeq,Nat.add_assoc]

omit [MeasurableSpace A] in
lemma sites_move (w : ℕ → A) : sites b P (tailSeq 1 w) = tailSeq 1 (sites b P w) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  change sites b P (tailSeq 1 w) i = true ↔ sites b P w (i+1) = true
  rw [site_iff,site_iff]
  apply chosen_move
  intro j
  change tailSeq j (tailSeq 1 w) ∈ P ↔ _
  rw [tail_add]
  rfl

end FlagRecovery.Erasure
end
