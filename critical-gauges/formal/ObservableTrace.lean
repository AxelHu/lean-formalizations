import PlanTrace
import ScalarGauge

/-! A linear dependence in the joint L² space would make the observed
cost track a symmetric statistic on the original one-sided stream. -/
noncomputable section
open MeasureTheory Filter Topology Set
namespace Critical.Selected

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure (M × A)} [IsProbabilityMeasure p] {W : Type*}
    [MeasurableSpace W] {ν : Measure W} {U : Type*}

def bill (p : Measure (M × A)) [IsProbabilityMeasure p] (m : ℝ) (i : M × A) :=
  m + -Real.log ((p.condKernel i.1).real {i.2})

theorem bill_measurable (m : ℝ) [Countable A] :
    Measurable (bill p m) := by
  apply measurable_from_prod_countable_left
  intro a
  have t := p.condKernel.measurable_coe (measurableSet_singleton a)
  exact measurable_const.add (t.ennreal_toReal.log).neg

theorem bounded_descend {X : Type*} [MeasurableSpace X] {μ : Measure X} {π : W → X}
    (law : MeasurePreserving π ν μ) (F : X → ℕ → ℝ) (mf : ∀ n, Measurable fun x => F x n)
    (ok : ∀ᵐ w ∂ν, ∃ K : ℝ, ∀ n, |F (π w) n| ≤ K) :
    ∀ᵐ x ∂μ, ∃ K : ℝ, ∀ n, |F x n| ≤ K := by
  have eq : {x | ∃ K : ℝ, ∀ n, |F x n| ≤ K} =
      ⋃ b : ℕ, ⋂ n, {x | |F x n| ≤ b} := by
    ext x
    simp only [mem_setOf_eq,mem_iUnion,mem_iInter]
    constructor
    · rintro ⟨K,hK⟩
      obtain ⟨b,hb⟩ := exists_nat_ge K
      exact ⟨b,fun n => (hK n).trans hb⟩
    · rintro ⟨b,hb⟩
      exact ⟨b,hb⟩
  rw [← law.map_eq]
  refine (ae_map_iff law.measurable.aemeasurable ?_).mpr ok
  rw [eq]
  exact MeasurableSet.iUnion fun b =>
    MeasurableSet.iInter fun n => measurableSet_le (mf n).abs measurable_const

theorem symmetric_track [Countable A] {π : W → Paths M A}
    (law : MeasurePreserving π ν (marked p)) (F : (ℕ → M × A) → ℕ → ℝ)
    (mf : ∀ n, Measurable fun x => F x n)
    (shift : W ≃ᵐ W) (info : Lp ℝ 2 ν) (m h : ℝ)
    (signal : ∀ᵐ w ∂ν, ∀ n : ℕ,
      -Real.log ((p.condKernel ((π w).1 n)).real {(π w).2 n}) - h = info (shift^[n] w))
    (approx : ∀ᵐ w ∂ν, ∃ B, ∀ n : ℕ, |F (pack (π w)) n - n * m - addUp shift info w n| ≤ B) :
    ∀ᵐ a ∂Shuffle.letters p, ∃ K, ∀ n,
      |F a n - ∑ j ∈ Finset.range n, bill p (m - h) (a j)| ≤ K := by
  apply bounded_descend ((packed p).comp law)
    (fun x n => F x n - ∑ j ∈ Finset.range n, bill p (m - h) (x j))
  · intro n
    exact (mf n).sub (Finset.measurable_fun_sum _ fun i _ =>
      (bill_measurable _).comp (measurable_pi_apply i))
  · filter_upwards [approx,signal] with w hw eq
    obtain ⟨B,hB⟩ := hw
    refine ⟨B,fun n => ?_⟩
    have he (j : ℕ) : bill p (m - h) (pack (π w) j) = m + info (shift^[j] w) := by
      rw [← eq j,bill]
      simp only [pack]
      ring
    simp only [Function.comp_apply,he,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,← sub_sub]
    exact hB n

end Critical.Selected
