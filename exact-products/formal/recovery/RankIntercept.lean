import GrowthRates
import ReverseInformation

/-! ### SingularSurplus -/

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

/-- Remainder of the excess information over its limiting slope,
starting with gain number n. In particular, the intercept is the value at zero. -/
def surplus (p : Measure A) [IsProbabilityMeasure p]
    (v : (ℕ → A) → Y) (g : (ℕ → A) → Z) (n : ℕ) : ℝ≥0∞ :=
  ∑' j, (stepInfo p v g (n + j) - floorInfo p v g)

lemma series_cut (a : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ i ∈ Finset.range n, a i) + ∑' j, a (n+j) = ∑' i, a i := by
  have h := (ENNReal.tendsto_nat_tsum a).comp (tendsto_add_atTop_nat n)
  have b := (ENNReal.tendsto_nat_tsum (fun j ↦ a (n+j))).const_add
    (∑ i ∈ Finset.range n, a i)
  apply tendsto_nhds_unique b
  simpa only [Function.comp_def, Nat.add_comm _ n, Finset.sum_range_add] using h

omit [MeasurableSMul₂ G Z] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Z] [Nonempty Z] in
lemma waiting_mean (hL : Measurable L) (k m : ℕ) (hm : 0 < m)
    (h : waiting K p L k m < 1) :
    ∑' j, waiting K p L k j ≤ (m : ℝ≥0∞)/(1-waiting K p L k m) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le (wait_sum K p hL k m hm h)

lemma surplus_le (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞)
    (hk : ∀ j, ∀ᵐ w ∂iid p, k ≤ K.size (productAt L j w)) (n : ℕ) :
    surplus p v g n ≤ spent p v g * waiting K p L k n * ∑' j, waiting K p L k j := by
  rw [surplus, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  apply tsub_le_iff_left.mpr
  refine (floor_bound K D hL hg he hi hk (n+j)).trans (add_le_add le_rfl ?_)
  rw [mul_assoc, Nat.add_comm n j]
  exact mul_le_mul_right (wait_add K p hL k j n) _

/-- The affine intercept and the deficit at depth n are parts of a
single series. The identity is valid before establishing finiteness. -/
lemma surplus_cut (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hg : Measurable g) (n : ℕ) :
    excess (iid p) v (takeWord n) g + surplus p v g n =
      n • floorInfo p v g + surplus p v g 0 := by
  have eq : excess (iid p) v (takeWord n) g =
      ∑ j ∈ Finset.range n, stepInfo p v g j := by
    have h := gains D hg n
    unfold amount at h
    rw [track,Function.comp_id] at h
    exact h
  have h (j : ℕ) : stepInfo p v g j =
      floorInfo p v g + (stepInfo p v g j - floorInfo p v g) :=
    (add_tsub_cancel_of_le (iInf_le (stepInfo p v g) j)).symm
  rw [eq, Finset.sum_congr rfl (fun j _ ↦ h j), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, add_assoc]
  simp only [surplus, Nat.zero_add]
  rw [series_cut (fun j ↦ stepInfo p v g j - floorInfo p v g) n]

end FlagRecovery.Increments

/-! ### SingularIntercept -/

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

/-- The entropy of the inverse image on the one-sided tape. -/
def inverseCost (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (g : (ℕ → A) → Z) (n : ℕ) : ℝ≥0∞ :=
  entropy (iid p) (fun x ↦ ((v x,takeWord n x),g x)) (g ∘ tailSeq n)

omit [MeasurableMul₂ G] in
theorem tape_balance (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞) (n : ℕ) :
    excess (iid p) v (takeWord n) g =
      n • floorInfo p v g + inverseCost p v g n := by
  obtain ⟨Q,hQ,_,hf⟩ := D.fresh
  let u := fun t : (Y × A) × Z ↦ L t.1.2 • t.2
  have hu : Measurable u := by unfold u; fun_prop
  let M : Motion Y A Z := ⟨Q,hQ,D.push,D.map_push,u,hu⟩
  have R : Realizes M (iid p) v (fun w ↦ w 0) g (tailSeq 1) :=
    ⟨D.observable,D.letter,hg,D.shift,hf,D.forward,he.mono fun _ e ↦ e.symm,
      D.pull,D.map_pull,D.backward⟩
  have code : ∀ᵐ w ∂iid p, g (tape (tailSeq 1) (fun u ↦ u 0) w) = g w := by
    rw [track]
    exact Eventually.of_forall fun _ ↦ rfl
  have e := inverse_balance R (G := fun t ↦ g t.2) (hg.comp measurable_snd) code hi n
  unfold amount at e
  rw [track,times,Function.comp_id] at e
  exact e

omit [MeasurableMul₂ G] in
lemma inverse_partial (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞) (n : ℕ) :
    inverseCost p v g n = ∑ j ∈ Finset.range n, (stepInfo p v g j - floorInfo p v g) := by
  have h := gains D hg n
  unfold amount at h
  rw [track,Function.comp_id,tape_balance D hL hg he hi] at h
  change n • floorInfo p v g + inverseCost p v g n =
    ∑ j ∈ Finset.range n, stepInfo p v g j at h
  have a (j : ℕ) : stepInfo p v g j =
      floorInfo p v g + (stepInfo p v g j - floorInfo p v g) :=
    (add_tsub_cancel_of_le (iInf_le (stepInfo p v g) j)).symm
  rw [Finset.sum_congr rfl (fun j _ ↦ a j), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range] at h
  have h₀ : stepInfo p v g 0 ≠ ∞ := by
    unfold stepInfo
    rw [gain_zero D hg]
    exact hi
  have hn : n • floorInfo p v g ≠ ∞ := by
    rw [nsmul_eq_mul]
    exact ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top h₀ (iInf_le _ 0))
  exact (ENNReal.add_right_inj hn).mp h

omit [MeasurableMul₂ G] in
theorem inverse_asymptote (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞) :
    Tendsto (inverseCost p v g) atTop (𝓝 (surplus p v g 0)) ∧
    ∀ n, inverseCost p v g n + surplus p v g n = surplus p v g 0 := by
  have h := inverse_partial D hL hg he hi
  constructor
  · rw [funext h]
    simp only [surplus,Nat.zero_add]
    exact ENNReal.tendsto_nat_tsum _
  intro n
  rw [h]
  simp only [surplus,Nat.zero_add]
  exact series_cut (fun j ↦ stepInfo p v g j - floorInfo p v g) n

end FlagRecovery.Increments

/-! ### SingularPassage -/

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
    [Monoid G] [MulAction G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}


variable (K : Rank G Z)

/-- With infinite waiting allowed, count the prefixes strictly above threshold. -/
def passage (L : A → G) (k : ℕ) (w : ℕ → A) : ℝ≥0∞ :=
  ∑' j, {u | k < K.size (productAt L j u)}.indicator (1 : (ℕ → A) → ℝ≥0∞) w

omit [MeasurableSpace A] in
lemma rank_steps (L : A → G) (w : ℕ → A) :
    Antitone (fun n ↦ K.size (productAt L n w)) := by
  intro n m h
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h
  subst m
  dsimp only
  rw [Nat.add_comm n j, products_split]
  exact K.outer _ _

omit [MeasurableSpace A] in
theorem passage_event (L : A → G) (k n : ℕ) (w : ℕ → A) :
    (n : ℝ≥0∞) < passage K L k w ↔ k < K.size (productAt L n w) := by
  classical
  let a := fun j ↦ {u | k < K.size (productAt L j u)}.indicator (1 : (ℕ → A) → ℝ≥0∞) w
  change ↑n < ∑' j, a j ↔ _
  constructor
  · intro hl
    by_contra! h
    have e : ∑' j, a (n+j) = 0 := by
      have hz (j : ℕ) : a (n+j) = 0 := by
        apply Set.indicator_of_notMem
        exact not_lt.mpr ((rank_steps K L w (Nat.le_add_right n j)).trans h)
      simp only [hz, tsum_zero]
    have l : ∑ i ∈ Finset.range n, a i ≤ ∑ _i ∈ Finset.range n, (1 : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro j _
      unfold a
      simp only [Set.indicator]
      split <;> simp
    rw [← series_cut a n,e,add_zero] at hl
    exact hl.not_ge (by simpa using l)
  · intro h
    have e : ∑ i ∈ Finset.range (n+1), a i = ∑ _i ∈ Finset.range (n+1), (1 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have z := h.trans_le (rank_steps K L w (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      simp [a,z]
    rw [← series_cut a (n+1), e]
    apply lt_of_lt_of_le _ (le_add_right le_rfl)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.lt_succ_self n

variable [MeasurableMul₂ G]

lemma passage_map (hL : Measurable L) (k : ℕ) :
    Measurable (passage K L k) := by
  exact Measurable.ennreal_tsum fun j ↦ measurable_one.indicator (test_size K hL k j)

lemma passage_mean (p : Measure A) [IsProbabilityMeasure p] (hL : Measurable L) (k : ℕ) :
    ∫⁻ w, passage K L k w ∂iid p = ∑' j, waiting K p L k j := by
  unfold passage
  rw [lintegral_tsum (fun j ↦ (measurable_one.indicator (test_size K hL k j)).aemeasurable)]
  exact tsum_congr fun j ↦ lintegral_indicator_one (test_size K hL k j)

end FlagRecovery.Increments

/-! ### SingularAsymptote -/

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

/-- Exact intercept estimate at any available minimum-rank block length.
The waiting time is on the original tape. No deterministic upper bound on it
is required. The upper tail is multiplied by the actual failure probability. -/
theorem sharp_offset (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞)
    (hk : ∀ j, ∀ᵐ w ∂iid p, k ≤ K.size (productAt L j w))
    {m : ℕ} (hm : 0 < m) (hf : waiting K p L k m < 1) :
    let t := passage K L k
    let b := ∫⁻ w, t w ∂iid p
    let C := surplus p v g 0
    b ≤ (m : ℝ≥0∞)/(1 - waiting K p L k m) ∧
    (∀ᵐ w ∂iid p, t w < ∞ ∧ ∀ n : ℕ, t w ≤ ↑n ↔ K.size (productAt L n w) = k) ∧
    C ≤ spent p v g * b ∧ C ≠ ∞ ∧
    Tendsto (inverseCost p v g) atTop (𝓝 C) ∧
    ∀ n, inverseCost p v g n + surplus p v g n = C ∧
      excess (iid p) v (takeWord n) g + surplus p v g n = n • floorInfo p v g + C ∧
      surplus p v g n ≤ spent p v g * waiting K p L k n * b ∧
      waiting K p L k n ≤ (waiting K p L k m)^(n/m) := by
  have b : ∫⁻ w, passage K L k w ∂iid p ≤ (m : ℝ≥0∞)/(1-waiting K p L k m) := by
    rw [passage_mean K p hL]
    exact waiting_mean K hL k m hm hf
  have hb : ∫⁻ w, passage K L k w ∂iid p ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.div_ne_top (by simp) (tsub_pos_iff_lt.mpr hf).ne') b
  have tail (n : ℕ) : surplus p v g n ≤
      spent p v g * waiting K p L k n * ∫⁻ w, passage K L k w ∂iid p := by
    rw [passage_mean K p hL]
    exact surplus_le K D hL hg he hi hk n
  have init : surplus p v g 0 ≤ spent p v g * ∫⁻ w, passage K L k w ∂iid p := by
    refine (tail 0).trans (mul_le_mul_left ?_ _)
    simpa using mul_le_mul_right (wait_le K p L k 0) (spent p v g)
  obtain ⟨limit,split⟩ := inverse_asymptote D hL hg he hi
  refine ⟨b,?_,init,ne_top_of_le_ne_top (ENNReal.mul_ne_top hi hb) init, limit,
    fun n ↦ ⟨split n,surplus_cut D hg n,tail n,wait_geometric K p hL k m n⟩⟩
  filter_upwards [ae_lt_top (passage_map K hL k) hb, ae_all_iff.mpr hk] with w hw hw'
  refine ⟨hw,fun n ↦ ?_⟩
  rw [← not_lt,passage_event,not_lt]
  exact ⟨fun a ↦ le_antisymm a (hw' n), fun a ↦ a.le⟩

end FlagRecovery.Increments
