import Descent.Local

/-! # Entropy tensorization with a finite erasure set -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Sensitivity

section Divide

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {Ω C D P Q X Y U V : Type*} [MeasurableSpace Ω] {r : Measure Ω} [IsProbabilityMeasure r]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace P] [StandardBorelSpace P] [Nonempty P]
    [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    {c : Ω → C} {d : Ω → D} {a : Ω → P} {b : Ω → Q}
    {x : Ω → X} {y : Ω → Y} {u : Ω → U} {v : Ω → V}
/-- Separate extra observations of independent variables preserve their
conditional independence. This argument also works with infinite entropy. -/
theorem divided (ht : Measurable c) (ha : Measurable a) (hb : Measurable b)
    (hx : Measurable x) (hy : Measurable y)
    (h : excess r c (fun w => (a w,x w)) (fun w => (b w,y w)) = 0) :
    excess r (fun w => ((c w,a w),b w)) x y = 0 := by
  rw [swap_cost ht (ha.prodMk hx) (hb.prodMk hy),chain_cost ht (hb.prodMk hy) ha hx,
    add_eq_zero] at h
  have hv := h.2
  rw [swap_cost (ht.prodMk ha) (hb.prodMk hy) hx,chain_cost (ht.prodMk ha) hx hb hy,
    add_eq_zero] at hv
  exact hv.2

theorem insert_block (hc : Measurable c) (hd : Measurable d) (hx : Measurable x)
    (hy : Measurable y) (h : excess r c x y = 0) :
    entropy r c d ≤ entropy r (fun w => (c w,x w)) d +
      entropy r (fun w => (c w,y w)) d := by
  rw [entropy_refine hc hx hd,add_comm]
  apply add_le_add_right
  apply (post_cost hc hx (hy.prodMk hd) hd measurable_snd.snd (ae_of_all _ fun _ => rfl)).trans
  rw [chain_cost hc hx hy hd,h,zero_add,swap_cost (hc.prodMk hy) hx hd]
  rw [entropy_refine (hc.prodMk hy) hx hd,swap_cost (hc.prodMk hy) hx hd]
  exact le_self_add

end Divide

section Weld

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
def weld (i k : ℕ) (z : (Fin i → A) × (Fin k → A)) : Fin (i+k) → A :=
  fun j => if h : j.val < i then z.1 ⟨j,h⟩ else z.2 ⟨j.val-i,by omega⟩

def start (i k : ℕ) (z : Fin (i+k) → A) : Fin i → A :=
  fun j => z ⟨j,by omega⟩

def finish (i k : ℕ) (z : Fin (i+k) → A) : Fin k → A :=
  fun j => z ⟨j.val+i,by omega⟩

omit [StandardBorelSpace A] [Nonempty A] in
theorem weld_meas (i k : ℕ) : Measurable (weld (A := A) i k) := by
  apply measurable_pi_lambda
  intro j
  unfold weld
  split
  · exact (measurable_pi_apply _).comp measurable_fst
  exact (measurable_pi_apply _).comp measurable_snd

omit [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] in
theorem weld_read (i k : ℕ) (w : ℕ → A) :
    weld i k (takeWord i w,block i k w) = takeWord (i+k) w := by
  funext j
  unfold weld
  split
  · rfl
  next h =>
    change w (j.val-i+i) = w j.val
    rw [Nat.sub_add_cancel (le_of_not_gt h)]

def ahead (t : A → A) (n i : ℕ) (w : ℕ → A) := (maskWord t n w,takeWord i w)

def hole (t : A → A) (n i k : ℕ) (w : ℕ → A) := (ahead t n i w,tailSeq (i+k) w)

omit [StandardBorelSpace A] [Nonempty A] in
theorem ahead_meas (ht : Measurable t) (n i : ℕ) : Measurable (ahead t n i) :=
  (measurable_maskWord ht n).prodMk (measurable_takeWord i)

omit [StandardBorelSpace A] [Nonempty A] in
theorem hole_meas (ht : Measurable t) (n i k : ℕ) : Measurable (hole t n i k) :=
  (ahead_meas ht n i).prodMk (measurable_tailSeq _)

end Weld

section Side

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
def side (t : A → A) (i k r : ℕ) (w : ℕ → A) :=
  (((),ahead t (i+k) i w),maskWord t r (tailSeq (i+k) w))

omit [StandardBorelSpace A] [Nonempty A] in
theorem side_meas (ht : Measurable t) (i k r : ℕ) : Measurable (side t i k r) :=
  (measurable_const.prodMk (ahead_meas ht _ _)).prodMk
    ((measurable_maskWord ht r).comp (measurable_tailSeq _))

/-- The actual raw block and the entire remaining raw suffix are
conditionally independent given the raw past and the finite mask. -/
theorem separated (p : Measure A) [IsProbabilityMeasure p]
    (ht : Measurable t) (i k r : ℕ) :
    excess (iid p) (side t i k r) (block i k) (tailSeq (i+k)) = 0 := by
  have ha := ahead_meas ht (i+k) i
  have hb := (measurable_maskWord ht r).comp (measurable_tailSeq (i+k))
  have hx := measurable_block (A := A) i k
  have hy := measurable_tailSeq (A := A) (i+k)
  refine divided (c := fun _ => ()) measurable_const ha hb hx hy ?_
  have hc : AtCut p (fun _ => i+k)
      (fun w => ((),ahead t (i+k) i w,block i k w)) := by
    apply fixed_report (measurable_const.prodMk (ha.prodMk hx))
      (f := fun z => ((),(t ∘ z,start i k z),finish i k z))
    · refine measurable_const.prodMk (((packet_meas ht _).prodMk ?_).prodMk ?_)
      · exact measurable_pi_lambda _ fun _ => measurable_pi_apply _
      exact measurable_pi_lambda _ fun _ => measurable_pi_apply _
    exact ae_of_all _ fun _ => rfl
  exact free measurable_const hc ((measurable_maskWord ht r).prodMk measurable_id)

end Side

section Cut

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
variable {D : Type*} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {d : (ℕ → A) → D}
/-- Tensorisation at a cut. Charge only the uncertainty remaining
when all letters outside the chosen block have been supplied. -/
theorem cut (p : Measure A) [IsProbabilityMeasure p]
    (ht : Measurable t) (hd : Measurable d) (i k r : ℕ) :
    entropy (iid p) (ahead t (i+k+r) i) d ≤
      entropy (iid p) (ahead t (i+k+r) (i+k)) d +
      entropy (iid p) (hole t (i+k+r) i k) d := by
  have hs := side_meas ht i k r
  have hb := measurable_block (A := A) i k
  have ha := ahead_meas ht (i+k+r) i
  have hu := measurable_tailSeq (A := A) (i+k)
  refine (decrease hs hd ha (f := fun z =>
    (((),(start (i+k) r z.1,z.2)),finish (i+k) r z.1)) ?_
      (ae_of_all _ fun _ => rfl)).trans ?_
  · exact (measurable_const.prodMk ((measurable_pi_lambda _ fun _ =>
      (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp measurable_fst)
  apply (insert_block hs hd hb hu (separated p ht i k r)).trans
  apply add_le_add
  · refine decrease (ahead_meas ht _ _) hd (hs.prodMk hb)
      (f := fun z => (weld (i+k) r (z.1.1.2.1,z.1.2),weld i k (z.1.1.2.2,z.2))) ?_ ?_
    · exact ((weld_meas _ _).comp (measurable_fst.fst.snd.fst.prodMk
        measurable_fst.snd)).prodMk ((weld_meas _ _).comp
          (measurable_fst.fst.snd.snd.prodMk measurable_snd))
    exact ae_of_all _ fun w => Prod.ext (weld_read (i+k) r (t ∘ w)) (weld_read i k w)
  refine decrease (hole_meas ht _ _ _) hd (hs.prodMk hu)
    (f := fun z => ((weld (i+k) r (z.1.1.2.1,z.1.2),z.1.1.2.2),z.2)) ?_ ?_
  · exact (((weld_meas _ _).comp (measurable_fst.fst.snd.fst.prodMk
      measurable_fst.snd)).prodMk measurable_fst.fst.snd.snd).prodMk measurable_snd
  exact ae_of_all _ fun w => Prod.ext (Prod.ext (weld_read (i+k) r (t ∘ w)) rfl) rfl

end Cut

section Tensor

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
variable {D : Type*} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {d : (ℕ → A) → D}
/-- Block tensorisation in a masked word. The price is allowed to exceed
the entropy of a short terminal block. Neither the letters nor their
visible images have to have finite entropy. -/
theorem tensor {m r : ℕ} {K : ℝ≥0∞} {f : (Fin n → A) → D}
    (ht : Measurable t) (hf : Measurable f) (hr : n ≤ r*m)
    (h : ∀ i k, i+k ≤ n → k ≤ m →
      entropy (iid p) (hole t n i k) (f ∘ takeWord n) ≤ K) :
    entropy (iid p) (maskWord t n) (f ∘ takeWord n) ≤ r • K := by
  have hd := hf.comp (measurable_takeWord n)
  suffices ∀ s i : ℕ, i ≤ n → n ≤ i+s*m →
      entropy (iid p) (ahead t n i) (f ∘ takeWord n) ≤ s • K by
    refine (decrease (ahead_meas ht n 0) hd (measurable_maskWord ht n)
      (measurable_id.prodMk (measurable_const (a := (fun j : Fin 0 => Fin.elim0 j : Fin 0 → A))))
      ?_).trans (this r 0 (Nat.zero_le _) (by simpa using hr))
    exact ae_of_all _ fun _ => Prod.ext rfl (Subsingleton.elim _ _)
  intro s
  induction s with
  | zero =>
    intro i hi hn
    simp only [zero_mul,add_zero] at hn
    have he := le_antisymm hi hn
    subst i
    have hz : entropy (iid p) (ahead t n n) (f ∘ takeWord n) = 0 :=
      klDiv_eq_zero_iff.mpr (sufficient_of_reading (ahead_meas ht n n) hd hd
        (hf.comp measurable_snd) (ae_of_all _ fun _ => rfl))
    rw [hz,zero_smul]
  | succ s ih =>
    intro i hi hn
    rw [Nat.succ_mul] at hn
    let k := min m (n-i)
    have hk : k ≤ m := min_le_left _ _
    have hi' : i+k ≤ n := by unfold k; omega
    have hcut : entropy (iid p) (ahead t n i) (f ∘ takeWord n) ≤
        entropy (iid p) (ahead t n (i+k)) (f ∘ takeWord n) +
        entropy (iid p) (hole t n i k) (f ∘ takeWord n) := by
      have h' := cut p ht hd i k (n-(i+k))
      rw [show i+k+(n-(i+k)) = n by omega] at h'
      exact h'
    rw [succ_nsmul]
    exact hcut.trans (add_le_add (ih _ hi' (by unfold k; omega)) (h i k hi' hk))

end Tensor

end LocalTest.Masked.Sensitivity
end
