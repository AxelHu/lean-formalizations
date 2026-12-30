import CommonWitnesses
import ResolutionReader
import ErasurePrices

/-! ### ObserverLower -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address FlagRecovery.Stopped
open PairCost FlagRecovery.Polygon

variable {A Z Y : Type*} [Finite A] [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {g : (ℕ → A) → Z} {v : (ℕ → A) → Y} {r : ℝ}
    {p : Measure A} [IsProbabilityMeasure p]

open Kit

/-- Exact budget tuning and a simultaneous lower bound on a finite
collection of overlapping cylinders. The probability is on actual
independent posterior draws of the coded target. -/
theorem lower [Fintype (wide g r)] (hp : ∀ a, 0 < p {a})
    (hg : Continuous g) (hm : Measurable g) (hr : 0 < r)
    {x y : ℕ → A} (h : witnesses g r x y) :
    ∃ t : ℝ≥0∞, 0 < t ∧ ∀ ρ ≤ t,
      ∃ v : (ℕ → A) → View A, Nonempty (Record (iid p) v (tailSeq 1) (fun w ↦ w 0)) ∧
      excess (iid p) v (fun w ↦ w 0) g ≤ ENNReal.ofReal (log 2) * ρ ∧
      price p g r * ((2 : ℝ≥0∞)⁻¹ * ρ) ≤
        dispersion (iid p) v g (fun q ↦ far r q.2) := by
  obtain ⟨u,hu⟩ := choose_tapes g r
  obtain ⟨N,hN⟩ := listed_short (g := g) (r := r)
  obtain ⟨m,hpos,hmargin⟩ := common_depth hg h hu
  let K := twins x y h.1 m N hpos
  have he : K.equal_mass p := balanced _ _ _ _
  have hlen (i : wide g r) : i.val.length < K.width := by
    have hi := hN i
    unfold K Kit.width
    simp only [twins]
    omega
  obtain ⟨t,ht,level⟩ := K.tune hp
  refine ⟨t,ht,fun ρ hρ ↦ ?_⟩
  obtain ⟨B,hB,hb⟩ := level ρ hρ
  refine ⟨K.showAt B,⟨K.record hp hB⟩,?_,?_⟩
  · simpa only [hb] using K.information hm he hB
  have hc := K.several (n := fun i : wide g r ↦ i.val.length) (u := u) (d := fun _ ↦ 1)
    hp he hB hm (far_map r) hlen (distinct_tapes hu)
    (fun i ↦ pays_far hg h.1 hpos N hr.le (hmargin i))
  have hcyl (i : wide g r) : begins i.val.length (u i) = cylinder i.val := by
    rw [← cylinder_start,hu i]
  simpa only [price,hcyl,hb,one_mul] using hc

end FlagRecovery.Erasure
end

/-! ### ObserverUnits -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open scoped ENNReal

def bit : ℝ≥0∞ := ENNReal.ofReal (log 2)
lemma bit_pos : 0 < bit := ENNReal.ofReal_pos.mpr (log_pos (by norm_num))
lemma bit_finite : bit ≠ ∞ := ENNReal.ofReal_ne_top

lemma double_bit : ENNReal.ofReal (2 * log 2) = 2 * bit := by
  rw [ENNReal.ofReal_mul (by norm_num)]
  norm_num [bit]

lemma price_units (ρ R q d : ℝ≥0∞)
    (hd : d ≤ bit * ρ) (hu : ENNReal.ofReal (2 * log 2) * q ≤ d * R)
    (hl : R * ((2 : ℝ≥0∞)⁻¹ * ρ) ≤ q) :
    q = (bit * ρ * R) / ENNReal.ofReal (2 * log 2) ∧ d * R = bit * ρ * R := by
  rw [double_bit] at hu ⊢
  have hh : 2 * bit * q = bit * ρ * R := by
    apply le_antisymm (hu.trans (mul_le_mul_left hd _))
    refine le_trans (le_of_eq ?_) (mul_le_mul_right hl _)
    calc
      bit * ρ * R = (2 * (2:ℝ≥0∞)⁻¹) * (bit * ρ * R) := by
        rw [ENNReal.mul_inv_cancel (by norm_num) (by finiteness),one_mul]
      _ = _ := by ac_rfl
  refine ⟨?_,le_antisymm (mul_le_mul_left hd _) (hh ▸ hu)⟩
  rw [← hh,mul_comm (2 * bit)]
  exact (ENNReal.mul_div_cancel_right (mul_ne_zero (by norm_num) bit_pos.ne')
    (ENNReal.mul_ne_top (by finiteness) bit_finite)).symm

end FlagRecovery.Erasure
end

/-! ### ObserverExact -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address FlagRecovery.Stopped
open PairCost FlagRecovery.Polygon

variable {A Z Y : Type*} [Finite A] [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {g : (ℕ → A) → Z} {v : (ℕ → A) → Y} {r : ℝ}
    {p : Measure A} [IsProbabilityMeasure p]

open Kit

variable [Nonempty A] {F : A × Z → Z}

def cost (p : Measure A) [IsProbabilityMeasure p] (g : (ℕ → A) → Z) (r : ℝ) : ℝ≥0∞ :=
  ∑' i : wide g r, iid p (cylinder i.val)

omit [TopologicalSpace A] [T2Space A] [CompactSpace A] [Nonempty A]
  [Finite A] [MeasurableSingletonClass A] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] [StandardBorelSpace Z] [Nonempty Z] in
lemma cost_eq [Fintype (wide g r)] : cost p g r = price p g r := tsum_fintype _

/-- Upper bound for any standard Borel record on the iid tape. -/
theorem ceiling (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hg : Continuous g) (hm : Measurable g) (hr : 0 < r)
    (hf : Measurable F) (he : ∀ᵐ w ∂iid p, g w = F (w 0,g (tailSeq 1 w)))
    {δ : ℝ≥0∞} (hδ : δ ≠ ∞) (hd : excess (iid p) v (fun w ↦ w 0) g ≤ δ) :
    dispersion (iid p) v g (fun q ↦ far r q.2) ≤
      δ * cost p g r / ENNReal.ofReal (2 * log 2) := by
  letI := (wide_finite hg hr).fintype
  have hl := upper (r := r) D hg hm hf he (ne_top_of_le_ne_top hδ hd)
  rw [cost_eq]
  have hs : ENNReal.ofReal (2 * log 2) ≠ 0 := by
    rw [double_bit]; exact mul_ne_zero (by norm_num) bit_pos.ne'
  apply (ENNReal.mul_le_mul_iff_right hs ENNReal.ofReal_ne_top).mp
  rw [ENNReal.mul_div_cancel hs ENNReal.ofReal_ne_top]
  exact hl.trans (mul_le_mul_left hd _)

/-- Exact small-budget attainment. One pair of addresses is enough
to witness all obstructing words. Only a forward update of the target
is required. A positive price forces the full budget to be used. -/
theorem attain (hp : ∀ a, 0 < p {a})
    (hg : Continuous g) (hm : Measurable g) (hr : 0 < r)
    (hf : Measurable F) (he : ∀ᵐ w ∂iid p, g w = F (w 0,g (tailSeq 1 w)))
    {x y : ℕ → A} (h : witnesses g r x y) :
    ∃ t : ℝ≥0∞, 0 < t ∧ t ≠ ∞ ∧ ∀ δ ≤ t,
      ∃ v : (ℕ → A) → View A, Nonempty (Record (iid p) v (tailSeq 1) (fun w ↦ w 0)) ∧
      excess (iid p) v (fun w ↦ w 0) g ≤ δ ∧
      (cost p g r ≠ 0 → excess (iid p) v (fun w ↦ w 0) g = δ) ∧
      dispersion (iid p) v g (fun q ↦ far r q.2) =
        δ * cost p g r / ENNReal.ofReal (2 * log 2) := by
  letI := (wide_finite hg hr).fintype
  obtain ⟨t,ht,hl⟩ := lower hp hg hm hr h
  have hu : bit * min t 1 ≠ ∞ :=
    ENNReal.mul_ne_top bit_finite (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  refine ⟨bit * min t 1,ENNReal.mul_pos bit_pos.ne' (lt_min ht zero_lt_one).ne',hu,?_⟩
  intro δ hδ
  let ρ := δ / bit
  have eq : bit * ρ = δ := ENNReal.mul_div_cancel bit_pos.ne' bit_finite
  have hρ : ρ ≤ t := (ENNReal.mul_le_mul_iff_right bit_pos.ne' bit_finite).mp
    (eq.le.trans (hδ.trans (mul_le_mul_right (min_le_left _ _) _)))
  obtain ⟨v,⟨D⟩,hd,hlo⟩ := hl ρ hρ
  have hd' := hd.trans eq.le
  have hup := upper (r := r) D hg hm hf he
    (ne_top_of_le_ne_top hu (hd'.trans hδ))
  obtain ⟨hpair,hcost⟩ := price_units ρ _ _ _ hd hup hlo
  rw [eq] at hpair hcost
  rw [cost_eq]
  exact ⟨v,⟨D⟩,hd',fun hz ↦ (ENNReal.mul_left_inj hz price_ne_top).mp hcost,hpair⟩

end FlagRecovery.Erasure
end
