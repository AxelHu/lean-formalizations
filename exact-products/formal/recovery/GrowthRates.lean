import RandomProducts
import EssentialRank

/-! ### IncrementDelay -/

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

lemma compare_gain (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞)
    (hk : ∀ j, ∀ᵐ w ∂iid p, k ≤ K.size (productAt L j w)) (n m : ℕ) :
    stepInfo p v g n ≤ stepInfo p v g (n+m) + spent p v g * waiting K p L k n := by
  let S := {w | k < K.size (productAt L n w)}
  have hS : MeasurableSet S := test_size K hL k n
  let c := S.indicator (fun _ ↦ spent p v g)
  have hc : Measurable c := measurable_const.indicator hS
  have hw : (∫⁻ w, c (tailSeq m w) ∂iid p) = spent p v g * waiting K p L k n := by
    rw [← lintegral_map hc (measurable_tailSeq m),tail_stationary]
    unfold c
    rw [lintegral_indicator hS,setLIntegral_const]
    rfl
  rw [shifting D hL hg he hi n m,averaged D hL hg he hi (n+m),← hw,
    ← lintegral_add_right _ (show Measurable (fun w ↦ c (tailSeq m w))
      from hc.comp (measurable_tailSeq m))]
  apply lintegral_mono_ae
  filter_upwards [hk (n+m)] with w h
  rw [products_split] at h ⊢
  by_cases hw : tailSeq m w ∈ S
  · unfold c
    rw [Set.indicator_of_mem hw]
    exact (value_le D.observable hg _).trans (le_add_left le_rfl)
  · have hs : K.size (productAt L n (tailSeq m w)) ≤ k := le_of_not_gt hw
    obtain ⟨f,hf,hf'⟩ := K.restore _ _ (le_antisymm (K.inner _ _) (hs.trans h))
    rw [value_return D.observable hg hf hf']
    exact le_add_right le_rfl

end FlagRecovery.Increments
end

/-! ### IncrementRate -/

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

def floorInfo (p : Measure A) [IsProbabilityMeasure p]
    (v : (ℕ → A) → Y) (g : (ℕ → A) → Z) := ⨅ n, stepInfo p v g n

omit [MeasurableMul₂ G] in
theorem value_limit (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w)) :
    Antitone (stepInfo p v g) ∧ Tendsto (stepInfo p v g) atTop (𝓝 (floorInfo p v g)) := by
  let H := fun t : (Y × A) × Z ↦ L t.1.2 • t.2
  have hH : Measurable H := by unfold H; fun_prop
  have h : Antitone (stepInfo p v g) := decreasing D hg hH (he.mono fun _ hx ↦ hx.symm)
  exact ⟨h,tendsto_atTop_iInf h⟩

lemma floor_bound (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞)
    (hk : ∀ j, ∀ᵐ w ∂iid p, k ≤ K.size (productAt L j w)) (n : ℕ) :
    stepInfo p v g n ≤ floorInfo p v g + spent p v g * waiting K p L k n := by
  unfold floorInfo
  rw [ENNReal.iInf_add]
  refine le_iInf fun m ↦ ?_
  have h := (value_limit D hL hg he).1 (show m ≤ n+m by omega)
  exact (compare_gain K D hL hg he hi hk n m).trans (add_le_add h le_rfl)

/-- The information retained by one more observation has an exponential
error controlled by the first passage to essential minimum rank. -/
theorem geometric (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞) :
    ∃ k m, 0 < m ∧ waiting K p L k m < 1 ∧
      ∀ n, floorInfo p v g ≤ stepInfo p v g n ∧
          stepInfo p v g n ≤ floorInfo p v g +
            spent p v g * (waiting K p L k m)^(n/m) := by
  obtain ⟨k,m,hm,hf,hk⟩ := essential K p hL
  refine ⟨k,m,hm,hf,fun n ↦ ⟨iInf_le _ n,?_⟩⟩
  exact (floor_bound K D hL hg he hi hk n).trans
    (add_le_add le_rfl (mul_le_mul_right (wait_geometric K p hL k m n) _))

end FlagRecovery.Increments
end

/-! ### IncrementSumWait -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail FlagRecovery.Barrier.Address

variable {A G Z : Type*} [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MeasurableMul₂ G] [MulAction G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}


variable (K : Rank G Z)

lemma renewal_cost {q : ℝ≥0∞} (h : q < 1) (m : ℕ) :
    (m : ℝ≥0∞) + q * ((m : ℝ≥0∞)/(1-q)) = (m : ℝ≥0∞)/(1-q) := by
  have hp : (1-q) ≠ 0 := (tsub_pos_iff_lt.mpr h).ne'
  have hn : (1-q) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  let B := (m : ℝ≥0∞)/(1-q)
  have e : (1-q)*B = (m : ℝ≥0∞) := ENNReal.mul_div_cancel hp hn
  change (m : ℝ≥0∞) + q * B = B
  nth_rw 1 [← e]
  rw [← add_mul,tsub_add_cancel_of_le h.le,one_mul]

lemma wait_sum (p : Measure A) [IsProbabilityMeasure p] (hL : Measurable L)
    (k m : ℕ) (hm : 0 < m) (h : waiting K p L k m < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, waiting K p L k j ≤ (m : ℝ≥0∞)/(1-waiting K p L k m) := by
  have small (l : ℕ) : ∑ j ∈ Finset.range l, waiting K p L k j ≤ (l : ℝ≥0∞) := by
    simpa using Finset.sum_le_sum (s := Finset.range l) (fun j _ ↦ wait_le K p L k j)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_total n m with hnm|hmn
    · have hx : (n : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hnm
      rw [← renewal_cost h m]
      exact (small n).trans (hx.trans (le_add_right le_rfl))
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hmn
    subst n
    have hu := ih b (by omega)
    rw [Finset.sum_range_add, ← renewal_cost h m]
    refine add_le_add (small m) ?_
    refine le_trans ?_ (mul_le_mul_right hu _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Nat.add_comm m i]
    exact wait_add K p hL k i m

end FlagRecovery.Increments
end

/-! ### IncrementBound -/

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

/-- The upper and lower bounds hold for every length simultaneously.
Their gap is at most the one-step information times a block estimate
for the expected time to the minimum rank. -/
theorem linear_growth (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞) :
    ∃ k m, 0 < m ∧ waiting K p L k m < 1 ∧
      ∀ n,
        n • floorInfo p v g ≤ excess (iid p) v (takeWord n) g ∧
        excess (iid p) v (takeWord n) g ≤ n • floorInfo p v g +
          spent p v g * (m / (1 - waiting K p L k m)) := by
  obtain ⟨k,m,hm,hf,hk⟩ := essential K p hL
  refine ⟨k,m,hm,hf,?_⟩
  intro n
  have eq : excess (iid p) v (takeWord n) g =
      ∑ j ∈ Finset.range n, stepInfo p v g j := by
    have h := gains D hg n
    unfold amount at h
    rw [track,Function.comp_id] at h
    exact h
  rw [eq]
  constructor
  · have h := Finset.sum_le_sum (s := Finset.range n)
      (fun j _ ↦ show floorInfo p v g ≤ stepInfo p v g j from iInf_le _ j)
    simpa using h
  · have h := Finset.sum_le_sum (s := Finset.range n)
      (fun j _ ↦ floor_bound K D hL hg he hi hk j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_right (wait_sum K p hL k m hm hf n) _))

end FlagRecovery.Increments
end
