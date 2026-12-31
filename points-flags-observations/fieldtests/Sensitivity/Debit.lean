import Sensitivity.Average

/-! # One budget for the joint report and all local tests -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Sensitivity

section Joint

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
section Accounts

variable {Ω C X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace Y] [Nonempty Y] {r : Measure Ω} [IsProbabilityMeasure r]
    {c : Ω → C} {a : Ω → X} {v : Ω → Y}

variable [StandardBorelSpace C] [Nonempty C]
    {M D : Type*} [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {m : Ω → M} {d : Ω → D}

/-- Credit the information in the mask and the report jointly. -/
theorem jointly {W Z : Type*} [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {w : Ω → W} {y : Ω → Z}
    (hm : Measurable m) (hc : Measurable c) (hd : Measurable d)
    (ha : Measurable a) (hv : Measurable v) (hw : Measurable w) (hy : Measurable y)
    {f : M × W → (C × D) × X} (hf : Measurable f)
    (he : ∀ᵐ z ∂r, f (m z,w z) = ((c z,d z),a z))
    {g : M × Y → Z} (hg : Measurable g) (hr : ∀ᵐ z ∂r, g (m z,v z) = y z) :
    excess r m (fun z => (c z,d z)) y + excess r (fun z => (m z,c z,d z)) a v ≤ excess r m w v := by
  rw [swap_cost hm hw hv]
  apply le_trans _ (post_cost hm hv hw ((hc.prodMk hd).prodMk ha) hf he)
  rw [chain_cost hm hv (hc.prodMk hd) ha,swap_cost (hm.prodMk (hc.prodMk hd)) ha hv]
  apply add_le_add_left _ _
  rw [swap_cost hm hv (hc.prodMk hd)]
  exact post_cost hm (hc.prodMk hd) hv hy hg hr

end Accounts

section Cover

variable {A M D : Type*} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace D]
    {m : A → M} {t : A → A} {n : ℕ} {d : (Fin n → A) → D}

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M]
    [StandardBorelSpace D] [Nonempty D] {G : Type*} [MeasurableSpace G] [Monoid G]
    [StandardBorelSpace G] [MeasurableMul₂ G] {L : A → G}

theorem masked_cover (p : Measure A) [IsProbabilityMeasure p] (hL : Measurable L)
    (hm : Measurable m) (ht : Measurable t) (hd : Measurable d) :
    walk_entropy p L (augment m t) n ≤
      entropy (iid p) (fun w => (marks m w,maskWord t n w)) (d ∘ takeWord n) +
      entropy (iid p) (evidence m t d) (productAt L n) := by
  let f := fun z : ℕ → M × A => (Prod.fst ∘ z,Prod.snd ∘ takeWord n z)
  have hf : Measurable f := by
    exact (measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst).prodMk
      (measurable_pi_lambda _ fun j => ((measurable_pi_apply j).comp (measurable_takeWord n)).snd)
  exact conditional_cover (iid p) (measurable_marks hm) (measurable_maskWord ht n)
    (hd.comp (measurable_takeWord n)) (measurable_productAt hL n)
    (measurable_marks (measurable_augment hm ht)) hf (ae_of_all _ fun _ => rfl)

end Cover

end Joint

section Debit

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {D : Type*} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {t : A → A} {n k : ℕ} {d : (Fin n → A) → D}

/-- The mask and the report use the same prefix. Since both are paid
jointly, we may subtract their full joint information. -/
theorem joint_budget (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (ht : Measurable t) (hd : Measurable d) (k : ℕ) :
    excess (iid p) (marks m) (fun w => (maskWord t n w,d (takeWord n w))) v +
      excess (iid p) (evidence m t d) (productAt L n) (fun w => (block n k w,v w)) ≤
      (n+k) • excess (iid p) (marks m) first v := by
  have hu : Measurable (fun w : Fin n → A => t ∘ w) :=
    measurable_pi_lambda _ fun i => ht.comp (measurable_pi_apply i)
  refine le_trans ?_ (total hL hm hv he n k)
  exact jointly (measurable_marks hm) (measurable_maskWord ht n) (hd.comp (measurable_takeWord n))
    (measurable_productAt hL n) ((measurable_block n k).prodMk hv)
    (measurable_takeWord n) hv (((hu.prodMk hd).prodMk (measurable_position hL n)).comp measurable_snd)
    (ae_of_all _ fun _ => rfl) measurable_snd.snd (ae_of_all _ fun _ => rfl)

theorem joint_debit {s : ℝ} {e : ℝ≥0∞}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (ht : Measurable t) (hd : Measurable d) (k : ℕ)
    (lower : n • ENNReal.ofReal s ≤ excess (iid p) (marks m) (fun w => (maskWord t n w,d (takeWord n w))) v + e) :
    excess (iid p) (evidence m t d) (productAt L n) (fun w => (block n k w,v w)) ≤
      k • ENNReal.ofReal s + e := by
  have h := joint_budget hL hm hv he ht hd k
  rw [hi,add_smul] at h
  have hn : n • ENNReal.ofReal s ≠ ∞ := by
    rw [← ENNReal.ofReal_nsmul]; exact ENNReal.ofReal_ne_top
  apply ENNReal.le_of_add_le_add_left hn
  apply (add_le_add_left lower _).trans
  rw [add_right_comm,← add_assoc]
  exact add_le_add_left h _

end Debit

section Finite

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {D : Type*} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {t : A → A} {n k : ℕ} {d : (Fin n → A) → D}
/-- Conditional report expense and joint information credit. -/
theorem conditional_finite {s : ℝ} {e f : ℝ≥0∞} {l : ℕ} {u : Parameters} {B : Bundle A M D n → ℝ≥0∞}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (ht : Measurable t) (hd : Measurable d)
    (upper : entropy (iid p) (fun w => (marks m w,maskWord t n w)) (d ∘ takeWord n) ≤ n • ENNReal.ofReal s + f)
    (lower : n • ENNReal.ofReal s ≤ excess (iid p) (marks m) (fun w => (maskWord t n w,d (takeWord n w))) v + e)
    (hb : u.b ≤ 1) (hl : u.threshold ≤ l) (tests : trials p L m t d hv u k l B) :
    walk_entropy p L (augment m t) n ≤ n • ENNReal.ofReal s + f +
      ENNReal.ofReal u.constant * (k • ENNReal.ofReal s + e +
        ENNReal.ofReal (exp (-(l:ℝ))) * ∫⁻ b, B b ∂(iid p).map (evidence m t d)) := by
  apply (masked_cover p hL hm ht hd).trans
  apply add_le_add upper
  have hj := (prefix_evidence p hm ht hd).report hL hv he (measurable_takeWord k)
  apply (conditional_bound u (measurable_evidence hm ht hd) (measurable_productAt hL n)
    ((measurable_block n k).prodMk hv) (experiment p G _ hv k) hj hb hl tests).trans
  exact mul_le_mul_right (add_le_add_left (joint_debit hL hm hv he hi ht hd k lower) _) _

end Finite

section Balance

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {t : A → A} {n k : ℕ} {d b : (Fin n → A) → ℕ}
    {s ε : ℝ}
structure Balance (p : Measure A) [IsProbabilityMeasure p] (m : A → M)
    (t : A → A) (d : (Fin n → A) → ℕ) (v : (ℕ → A) → Y) (s ε : ℝ) : Prop where
  upper : entropy (iid p) (fun w => (marks m w,maskWord t n w)) (d ∘ takeWord n) ≤
    n • ENNReal.ofReal s + n • ENNReal.ofReal ε
  lower : n • ENNReal.ofReal s ≤ excess (iid p) (marks m)
    (fun w => (maskWord t n w,d (takeWord n w))) v + n • ENNReal.ofReal ε

theorem balance (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (ht : Measurable t) (hd : Measurable d) (hb : Measurable b) (hε : 0 < ε)
    (h₁ : n • ENNReal.ofReal s ≤ entropy (iid p) (maskWord t n) (d ∘ takeWord n) +
      n • ENNReal.ofReal (ε/2))
    (h₂ : entropy (iid p) (maskWord t n) (b ∘ takeWord n)
      ≤ n • ENNReal.ofReal (ε/2/2))
    (h₃ : entropy (iid p)
      (fun w => (((marks m w,maskWord t n w),v w),b (takeWord n w))) (d ∘ takeWord n)
      ≤ n • ENNReal.ofReal (ε/2/2)) : Balance p m t d v s ε := by
  have hc := measurable_marks hm
  have ha := measurable_maskWord ht n
  have hd' := hd.comp (measurable_takeWord n)
  have hh := (conditional_bill (iid p) hc ha hd' (hb.comp (measurable_takeWord n)) hv).trans
    (add_le_add le_rfl (both_fees h₂ h₃))
  have hu := tag_info hL hm hv he hi ht hd
  refine ⟨hh.trans (add_le_add hu (nsmul_le_nsmul_right
    (ENNReal.ofReal_le_ofReal (half_le_self hε.le)) n)),?_⟩
  have hz := decrease (r := iid p) (hc.prodMk ha) hd' ha
    ((measurable_const (a := Classical.arbitrary (ℕ → M))).prodMk measurable_id)
    (ae_of_all _ fun _ => Prod.ext (Subsingleton.elim _ _) rfl)
  apply h₁.trans
  apply (add_le_add_left (hz.trans hh) _).trans
  rw [add_assoc]
  exact add_le_add_right (both_fees le_rfl le_rfl) _

end Balance

end LocalTest.Masked.Sensitivity
end
