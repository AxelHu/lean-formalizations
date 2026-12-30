import Agreement
import InfiniteObservations
import RelativeDecoding

/-! ### IncrementRecover -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Polygon FlagRecovery.Barrier.Address

variable {Y A G Z : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}

variable [MeasurableMul₂ G]

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z}


open FlagRecovery.PositionTail

variable (K : Rank G Z) {k : ℕ}

omit [Nonempty A] [Nonempty Y] [StandardBorelSpace A] [StandardBorelSpace Y] in
theorem rank_reader (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (ha : atomic (iid p) v g) (hk : ∀ j, ∀ᵐ w ∂iid p, k ≤ K.size (productAt L j w)) :
    ∃ d : G × Y → Z, Measurable d ∧ ∀ n, ∀ᵐ w ∂iid p,
      K.size (productAt L n w) = k → d (productAt L n w,v (tailSeq n w)) = g w := by
  obtain ⟨d,hd,hr⟩ := one_reader (G := G) p D.observable hg
  refine ⟨d,hd,fun n ↦ ?_⟩
  let U : ((Fin n → A) × (ℕ → A)) → G := fun t ↦ position L t.1
  have hu : Measurable U := (measurable_position hL n).comp measurable_fst
  let H := fun t : (Fin n → A) × (ℕ → A) ↦
    odds p v g (U t) = 0 → d (U t,v t.2) = U t • g t.2
  have hm : MeasurableSet {t | H t} := by
    have hm₁ := measurableSet_eq_fun ((odds_map p D.observable g).comp hu)
      (measurable_const (a := (0 : ℝ≥0∞)))
    have hm₂ := measurable_relation (hd.comp (hu.prodMk (D.observable.comp measurable_snd)))
      (hu.smul (hg.comp measurable_snd))
    simpa only [H,Function.comp_def,imp_iff_not_or] using hm₁.compl.union hm₂
  have hc : ∀ᵐ t ∂(iid p).map (fun w ↦ (takeWord n w,tailSeq n w)), H t := by
    rw [cut,Measure.ae_prod_iff_ae_ae hm]
    refine ae_of_all _ fun a ↦ ?_
    by_cases h : odds p v g (position L a) = 0
    · exact (hr _ h).mono fun _ h _ ↦ h
    · exact ae_of_all _ fun _ h' ↦ (h h').elim
  filter_upwards [ae_of_ae_map ((measurable_takeWord n).prodMk
    (measurable_tailSeq n)).aemeasurable hc, no_odds K D hL hg he ha hk n,
    equivariant_word he n] with w hw ho hw' e
  exact (hw (ho e)).trans hw'.symm

end FlagRecovery.Increments
end

/-! ### IncrementReadWord -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Polygon FlagRecovery.Barrier.Address

variable {Y A G Z : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}

variable [MeasurableMul₂ G]

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z}


open FlagRecovery.PositionTail

variable (K : Rank G Z) {k : ℕ}

omit [Nonempty A] [Nonempty Y] [StandardBorelSpace A] [StandardBorelSpace Y] in
theorem word_reader (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (ha : atomic (iid p) v g) (hk : ∀ j, ∀ᵐ w ∂iid p, k ≤ K.size (productAt L j w)) (n : ℕ) :
    ∃ d : Y × (Fin n → A) → Z, Measurable d ∧ ∀ᵐ w ∂iid p,
      K.size (productAt L n w) = k → d (v w,takeWord n w) = g w := by
  obtain ⟨d,hd,hr⟩ := rank_reader K D hL hg he ha hk
  obtain ⟨B⟩ := record_n D hL hg he n
  refine ⟨fun t ↦ d (position L t.2,B.pull t),
    hd.comp (((measurable_position hL n).comp measurable_snd).prodMk B.map_pull),?_⟩
  filter_upwards [hr n,B.backward] with w hw h' e
  rw [← h']
  exact hw e

end FlagRecovery.Increments
end

/-! ### IncrementSuccess -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Polygon FlagRecovery.Barrier.Address

variable {Y A G Z : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}

variable [MeasurableMul₂ G]

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z}


open FlagRecovery.PositionTail

variable (K : Rank G Z) {k : ℕ}

def chance (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (g : (ℕ → A) → Z) (n : ℕ) (d : Y × (Fin n → A) → Z) :=
  iid p {w | d (v w,takeWord n w) = g w}

omit [Nonempty A] [Nonempty Y] [StandardBorelSpace A] [StandardBorelSpace Y] in
theorem succeeds (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (ha : atomic (iid p) v g) (hk : ∀ j, ∀ᵐ w ∂iid p, k ≤ K.size (productAt L j w)) (n : ℕ) :
    ∃ d : Y × (Fin n → A) → Z, Measurable d ∧
      1 - waiting K p L k n ≤ chance p v g n d := by
  obtain ⟨d,hd,hr⟩ := word_reader K D hL hg he ha hk n
  refine ⟨d,hd,?_⟩
  rw [waiting,← prob_compl_eq_one_sub (test_size K hL k n)]
  apply measure_mono_ae
  filter_upwards [hr,hk n] with w h h' e
  exact h (le_antisymm (le_of_not_gt e) h')

end FlagRecovery.Increments
end

/-! ### IncrementRateZero -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Polygon FlagRecovery.Barrier.Address

variable {Y A G Z : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}

variable [MeasurableMul₂ G]

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z}


open FlagRecovery.PositionTail

variable (K : Rank G Z) {k : ℕ}

include K in
lemma atomic_rate (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞) (ha : atomic (iid p) v g) :
    floorInfo p v g = 0 := by
  obtain ⟨k,m,_,ht,hk⟩ := essential K p hL
  obtain ⟨d,hd,hr⟩ := one_reader (G := G) p D.observable hg
  have hlim := ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ht) (.inr hi)
  rw [mul_zero] at hlim
  refine le_antisymm (ge_of_tendsto hlim ?_) (zero_le _)
  refine Eventually.of_forall fun j ↦ ?_
  let n := m*j
  refine le_trans (show floorInfo p v g ≤ stepInfo p v g n from iInf_le _ n)
    (le_trans ?_ (mul_le_mul_right (wait_multiple K p hL k m j) (spent p v g)))
  let S := {w | k < K.size (productAt L n w)}
  have hS : MeasurableSet S := test_size K hL k n
  have ub : (∫⁻ w, S.indicator (fun _ ↦ spent p v g) w ∂iid p) =
      spent p v g * waiting K p L k n := by
    rw [lintegral_indicator hS,setLIntegral_const]
    rfl
  rw [averaged D hL hg he hi n,← ub]
  apply lintegral_mono_ae
  filter_upwards [no_odds K D hL hg he ha hk n, hk n] with w hw hw'
  by_cases e : w ∈ S
  · rw [Set.indicator_of_mem e]
    exact value_le D.observable hg _
  rw [Set.indicator_of_notMem e]
  apply le_of_eq
  have hz := hr _ (hw (le_antisymm (le_of_not_gt e) hw'))
  have hc : Measurable (fun t ↦ d (productAt L n w,t)) :=
    hd.comp (measurable_const.prodMk measurable_id)
  rw [value,excess,klDiv_eq_zero_iff]
  exact sufficient_of_reading D.observable (measurable_pi_apply 0)
    (measurable_const.smul hg) hc hz

end FlagRecovery.Increments
end
