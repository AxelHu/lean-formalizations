import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Transverse collisions with tail deletion

The auxiliary space I includes the entire prefix and the independent inverse
stationary centre. T is the original tail probability space. Families are
cut out of the *same* retained tail at each i, and no mass is normalized.
No discreteness of either probability space is needed.
-/

noncomputable section
namespace FlagRecovery

open Set MeasureTheory Metric
open scoped ENNReal

variable {I T K Y : Type*} [MeasurableSpace I] [MeasurableSpace T]
variable {μ : Measure I} {ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Integrate the cost for each fixed pair of prefixes and centres. -/
def cost (μ : Measure I) (ν : Measure T) (E : I → I → Set (T × T)) : ℝ≥0∞ :=
  ∫⁻ i, ∫⁻ j, (ν.prod ν) (E i j) ∂μ ∂μ

omit [IsProbabilityMeasure μ] in
/-- Occupying a common output cell suffices for a collision. -/
theorem lower [Fintype K] (E : I → I → Set (T × T)) (A B : K → Set (I × T))
    (hA : ∀ k, MeasurableSet (A k)) (hB : ∀ k, MeasurableSet (B k))
    (hd : Pairwise (Function.onFun Disjoint A))
    (hs : ∀ k i j t s, (i, t) ∈ A k → (j, s) ∈ B k → (t, s) ∈ E i j) :
    ∑ k, (μ.prod ν) (A k) * (μ.prod ν) (B k) ≤ cost μ ν E := by
  let a (k : K) (i : I) := ν (Prod.mk i ⁻¹' A k)
  let b (k : K) (i : I) := ν (Prod.mk i ⁻¹' B k)
  have ma (k : K) : Measurable (a k) := measurable_measure_prodMk_left (hA k)
  have mb (k : K) : Measurable (b k) := measurable_measure_prodMk_left (hB k)
  have outer (k : K) : (μ.prod ν) (A k) * (μ.prod ν) (B k) =
      ∫⁻ i, a k i * (μ.prod ν) (B k) ∂μ := by
    rw [lintegral_mul_const _ (ma k), Measure.prod_apply (hA k)]
  simp_rw [outer]
  rw [← lintegral_finset_sum Finset.univ (fun k _ => (ma k).mul_const ((μ.prod ν) (B k)))]
  apply lintegral_mono
  intro i
  have inner (k : K) : a k i * (μ.prod ν) (B k) = ∫⁻ j, a k i * b k j ∂μ := by
    rw [lintegral_const_mul _ (mb k), Measure.prod_apply (hB k)]
  simp_rw [inner]
  rw [← lintegral_finset_sum Finset.univ (fun k _ => (mb k).const_mul (a k i))]
  apply lintegral_mono
  intro j
  let D (k : K) := (Prod.mk i ⁻¹' A k) ×ˢ (Prod.mk j ⁻¹' B k)
  have hm (k : K) (_ : k ∈ Finset.univ) : MeasurableSet (D k) :=
    (measurable_prodMk_left (hA k)).prod (measurable_prodMk_left (hB k))
  have hpair : (↑(Finset.univ : Finset K) : Set K).PairwiseDisjoint D := by
    intro k _ k' _ hne
    apply disjoint_left.mpr
    intro z h h'
    exact disjoint_left.mp (hd hne) (show (i, z.1) ∈ A k from h.1) h'.1
  have hsub : (⋃ k ∈ Finset.univ, D k) ⊆ E i j := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    obtain ⟨_, hk⟩ := mem_iUnion.mp hk
    exact hs k i j _ _ hk.1 hk.2
  have h := measure_mono (μ := ν.prod ν) hsub
  rw [measure_biUnion_finset hpair hm] at h
  simpa only [D, Measure.prod_prod] using h

/-- Cauchy--Schwarz converts the common submeasure into a lower bound. -/
theorem common [Fintype K] (E : I → I → Set (T × T)) (A B : K → Set (I × T))
    (hA : ∀ k, MeasurableSet (A k)) (hB : ∀ k, MeasurableSet (B k))
    (hd : Pairwise (Function.onFun Disjoint A))
    (hs : ∀ k i j t s, (i, t) ∈ A k → (j, s) ∈ B k → (t, s) ∈ E i j)
    (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (h₁ : ∀ k, w k ≤ (μ.prod ν).real (A k))
    (h₂ : ∀ k, w k ≤ (μ.prod ν).real (B k))
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hu : cost μ ν E ≤ M) :
    (∑ k, w k) ^ 2 ≤ (Fintype.card K : ℝ) * M.toReal := by
  have h := ENNReal.toReal_mono hM ((lower E A B hA hB hd hs).trans hu)
  rw [ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at h
  have hh : ∑ k, w k ^ 2 ≤ M.toReal := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) h
    rw [pow_two, ENNReal.toReal_mul]
    exact mul_le_mul (h₁ k) (h₂ k) (hw k) ENNReal.toReal_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (Fintype.card K : ℝ)))
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : K => (1 : ℝ)) w


/-- A collision of two prefixes forces both outputs into the same small ball.
The cost of meeting at the coarser scale is paid separately, using the
surviving probability before the two families were cut out. -/
theorem upper [PseudoMetricSpace Y] (E : I → I → Set (T × T))
    (f : I → T → Y) (g : I → Set T) {R r a : ℝ} (hr : r ≤ R)
    {Q U : ℝ≥0∞} (hq : Q ≠ ∞)
    (half : ∀ i, (g i).Nonempty → 1 ≤ 2 * ν (g i))
    (wide : ∀ i t, t ∈ g i → ∀ s ∈ g i, dist (f i t) (f i s) ≤ 2 * R)
    (small : ∀ i y, ν (g i ∩ (f i ⁻¹' closedBall y a)) ≤ Q)
    (coarse : ∀ i t, t ∈ g i →
      (∫⁻ j, ν (f j ⁻¹' closedBall (f i t) (10 * R)) ∂μ) ≤ U)
    (close : ∀ i j z, z ∈ E i j → z.1 ∈ g i ∧ z.2 ∈ g j ∧
        dist (f i z.1) (f j z.2) ≤ r)
    (cross : ∀ i j, (E i j).Nonempty → ∃ y, ∀ z ∈ E i j,
        f i z.1 ∈ closedBall y a ∧ f j z.2 ∈ closedBall y a) :
    cost μ ν E ≤ (Q * Q * 2) * U := by
  have row (i : I) : (∫⁻ j, (ν.prod ν) (E i j) ∂μ) ≤ (Q * Q * 2) * U := by
    by_cases hi : (g i).Nonempty
    · obtain ⟨t, ht⟩ := hi
      let p (j : I) := ν (f j ⁻¹' closedBall (f i t) (10 * R))
      have bound (j : I) : (ν.prod ν) (E i j) ≤ Q * Q * 2 * p j := by
        by_cases hij : (E i j).Nonempty
        · obtain ⟨y, hy⟩ := cross i j hij
          have hsub : E i j ⊆
              (g i ∩ f i ⁻¹' closedBall y a) ×ˢ (g j ∩ f j ⁻¹' closedBall y a) := by
            intro z hz
            obtain ⟨hu, hv, _⟩ := close i j z hz
            exact ⟨⟨hu, (hy z hz).1⟩, hv, (hy z hz).2⟩
          have pair := measure_mono (μ := ν.prod ν) hsub
          rw [Measure.prod_prod] at pair
          obtain ⟨z, hz⟩ := hij
          obtain ⟨hu, hv, hc⟩ := close i j z hz
          have hj : ν (g j) ≤ p j := by
            apply measure_mono
            intro u u_mem
            change f j u ∈ closedBall (f i t) (10 * R)
            rw [mem_closedBall, dist_comm]
            have hn := dist_nonneg (x := f i t) (y := f i t)
            linarith [wide i t ht t ht, wide i t ht z.1 hu, wide j z.2 hv u u_mem,
              dist_triangle (f i t) (f i z.1) (f j u),
              dist_triangle (f i z.1) (f j z.2) (f j u)]
          have hp : 1 ≤ 2 * p j :=
            (half j ⟨z.2, hv⟩).trans (mul_le_mul_right hj 2)
          calc
            _ ≤ Q * Q := pair.trans (mul_le_mul' (small i y) (small j y))
            _ = Q * Q * 1 := (mul_one _).symm
            _ ≤ Q * Q * (2 * p j) := mul_le_mul_right hp _
            _ = _ := (mul_assoc _ _ _).symm
        · simp [not_nonempty_iff_eq_empty.mp hij]
      have hfin : Q * Q * 2 ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top hq hq) (by simp)
      calc
        _ ≤ ∫⁻ j, Q * Q * 2 * p j ∂μ := lintegral_mono bound
        _ = Q * Q * 2 * ∫⁻ j, p j ∂μ := lintegral_const_mul' _ _ hfin
        _ ≤ _ := mul_le_mul_right (coarse i t ht) _
    · have he (j : I) : E i j = ∅ :=
        not_nonempty_iff_eq_empty.mp (fun ⟨z, hz⟩ => hi ⟨_, (close i j z hz).1⟩)
      simp [he]
  apply le_trans (lintegral_mono (g := fun _ => Q * Q * 2 * U) row)
  simp

end FlagRecovery
