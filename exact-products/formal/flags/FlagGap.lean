import FlagCollision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! The strict exponent gap and its application to the two independent
estimates in FlagCollision. Dimensions and geometric estimates are inputs. -/
noncomputable section
namespace FlagRecovery
open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

def gap (a β δ l e : ℝ) :=
  2 * (β - e) * (l - 8 * e) - (δ + e) * l - 2 * e * (a - 4 * e)

theorem gap_near_zero {a β δ l : ℝ} (strict : δ < 2 * β) (hl : 0 < l) :
    ∀ᶠ e in 𝓝 (0 : ℝ), 0 < gap a β δ l e := by
  have c : Continuous (gap a β δ l) := by unfold gap; fun_prop
  apply c.continuousAt.eventually (lt_mem_nhds ?_)
  unfold gap
  nlinarith [mul_pos (sub_pos.mpr strict) hl]

/-- Even after paying for the entire packing, common mass must vanish. -/
theorem below {a β δ l e C m : ℝ} (h : 0 < gap a β δ l e) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop,
      (C * (2 : ℝ) ^ (((a - 4*e) + l) * (δ + e) * n)) *
        ((2 : ℝ) ^ (-((β - e) * (l - 8*e)) * n) *
         (2 : ℝ) ^ (-((β - e) * (l - 8*e)) * n) * 2 *
         (2 : ℝ) ^ (-((a - 4*e) * (δ - e)) * n)) < m ^ 2 := by
  let t := (2 : ℝ) ^ (-gap a β δ l e)
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr h)
  have conv : Tendsto (fun n : ℕ => (C * 2) * t ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht hu).const_mul (C * 2)
  filter_upwards [conv.eventually (gt_mem_nhds (pow_pos hm 2))] with n hn
  change C * 2 * t ^ n < m ^ 2 at hn
  unfold t at hn
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (-gap a β δ l e)] at hn
  apply lt_of_eq_of_lt _ hn
  unfold gap
  rw [show ((n : ℝ) * -(2 * (β - e) * (l - 8 * e) - (δ + e) * l - 2 * e * (a - 4 * e))) =
       ((a - 4*e) + l) * (δ + e) * n +
       -((β - e) * (l - 8*e)) * n +
       -((β - e) * (l - 8*e)) * n +
       -((a - 4*e) * (δ - e)) * n by ring]
  simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  ring


/-- An obstruction at a single scale. The radius for the transverse
intersection is independent of the radius defining a collision. -/
theorem no_common {I T K Y : Type*} [MeasurableSpace I] [MeasurableSpace T]
    {μ : Measure I} {ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Fintype K] [PseudoMetricSpace Y] (E : I → I → Set (T × T))
    (f : I → T → Y) (g : I → Set T) {R r a : ℝ} (hr : r ≤ R)
    {q u m N : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u)
    (half : ∀ i, (g i).Nonempty → 1 ≤ 2 * ν (g i))
    (wide : ∀ i t, t ∈ g i → ∀ s ∈ g i, dist (f i t) (f i s) ≤ 2 * R)
    (small : ∀ i y, ν (g i ∩ (f i ⁻¹' closedBall y a)) ≤ ENNReal.ofReal q)
    (coarse : ∀ i t, t ∈ g i →
      (∫⁻ j, ν (f j ⁻¹' closedBall (f i t) (10 * R)) ∂μ) ≤ ENNReal.ofReal u)
    (close : ∀ i j z, z ∈ E i j → z.1 ∈ g i ∧ z.2 ∈ g j ∧
        dist (f i z.1) (f j z.2) ≤ r)
    (cross : ∀ i j, (E i j).Nonempty → ∃ y, ∀ z ∈ E i j,
        f i z.1 ∈ closedBall y a ∧ f j z.2 ∈ closedBall y a)
    (A B : K → Set (I × T))
    (hA : ∀ k, MeasurableSet (A k)) (hB : ∀ k, MeasurableSet (B k))
    (hd : Pairwise (Function.onFun Disjoint A))
    (hs : ∀ k i j t s, (i, t) ∈ A k → (j, s) ∈ B k → (t, s) ∈ E i j)
    (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (h₁ : ∀ k, w k ≤ (μ.prod ν).real (A k))
    (h₂ : ∀ k, w k ≤ (μ.prod ν).real (B k))
    (hn : (Fintype.card K : ℝ) ≤ N) (hm : 0 < m)
    (decay : N * (q * q * 2 * u) < m ^ 2) : ∑ k, w k < m := by
  have cap := upper E f g hr ENNReal.ofReal_ne_top half wide small coarse close cross
  have h := common E A B hA hB hd hs w hw h₁ h₂ (by finiteness) cap
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq, ENNReal.toReal_ofReal hu,
    ENNReal.toReal_ofNat] at h
  have hsq := h.trans_lt ((mul_le_mul_of_nonneg_right hn (by positivity)).trans_lt decay)
  by_contra! he
  exact hsq.not_ge (pow_le_pow_left₀ hm.le he _)

end FlagRecovery
