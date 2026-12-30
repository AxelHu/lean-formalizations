import RareEvent
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
An arbitrary Borel rival chosen by the recorded grid value.
The section bound is on the original tail measure. It is only
required for the event, so that one can delete mass on either side
before the comparison. In particular no inverse grid mass occurs.
-/

noncomputable section
namespace FlagRecovery.Posterior
open Real MeasureTheory Set InformationTheory Filter ProbabilityTheory
open scoped Topology ENNReal

variable {T R Z B : Type*} [MeasurableSpace T] [MeasurableSpace R]

theorem frozen (ν : Measure T) [IsFiniteMeasure ν]
    (q : Z → Measure R) [∀ z, IsProbabilityMeasure (q z)]
    (s : Finset Z) (c : T → Z) {E : Set (T × R)} (hm : MeasurableSet E)
    (live : ∀ x y, (x,y) ∈ E → c x ∈ s)
    {a : ℝ≥0∞} (small : ∀ y : R, ν ((fun x => (x,y)) ⁻¹' E) ≤ a) :
    (∫⁻ x, q (c x) (Prod.mk x ⁻¹' E) ∂ν) ≤ s.card * a := by
  let f : Z → T → ℝ≥0∞ := fun z x => q z (Prod.mk x ⁻¹' E)
  have one (z : Z) : (∫⁻ x, f z x ∂ν) ≤ a := by
    change (∫⁻ x, q z (Prod.mk x ⁻¹' E) ∂ν) ≤ a
    rw [← Measure.prod_apply hm, Measure.prod_apply_symm hm]
    exact (lintegral_mono (g := fun _ => a) small).trans_eq (by simp)
  have many : ∀ x, q (c x) (Prod.mk x ⁻¹' E) ≤ ∑ z ∈ s, f z x := by
    intro x
    by_cases hx : c x ∈ s
    · exact Finset.single_le_sum (f := fun z => f z x) (fun _ _ => zero_le _) hx
    have empty : Prod.mk x ⁻¹' E = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y h => hx (live x y h)
    rw [empty, measure_empty]
    exact zero_le _
  refine (lintegral_mono many).trans ?_
  rw [lintegral_finset_sum s (f := f) (fun _ _ => measurable_measure_prodMk_left hm)]
  exact (Finset.sum_le_sum fun z _ => one z).trans_eq (by simp)

variable [MeasurableSpace B]

/-- Each value of the conditioning data may use its own list. No
measurability in that data of the lists or witnesses is needed. -/
def Covered (Q : Measure (B × T × R)) (E : Set (B × T × R))
    (Z : Type*) (N : ℕ) (a : ℝ≥0∞) : Prop :=
  ∃ (β : Measure B) (_ : IsProbabilityMeasure β)
    (κ : Kernel B (T × R)) (_ : IsMarkovKernel κ),
    Q = β.compProd κ ∧ MeasurableSet E ∧
    ∀ᵐ b ∂β, ∃ (ν : Measure T) (_ : IsFiniteMeasure ν)
      (q : Z → Measure R) (_ : ∀ z, IsProbabilityMeasure (q z))
      (s : Finset Z) (c : T → Z), s.card ≤ N ∧
      (κ b) (Prod.mk b ⁻¹' E) = (∫⁻ x, q (c x) ((fun y => (b,x,y)) ⁻¹' E) ∂ν) ∧
      (∀ x y, (b,x,y) ∈ E → c x ∈ s) ∧
      (∀ y, ν ((fun x => (b,x,y)) ⁻¹' E) ≤ a)

theorem covered_bound {Q : Measure (B × T × R)} {E : Set (B × T × R)}
    {N : ℕ} {a : ℝ≥0∞} (h : Covered Q E Z N a) :
    Q E ≤ N * a := by
  obtain ⟨β, hb, κ, hk, rfl, hm, h⟩ := h
  rw [Measure.compProd_apply hm]
  refine (lintegral_mono_ae (g := fun _ => N * a) ?_).trans_eq (by simp)
  filter_upwards [h] with b h
  obtain ⟨ν, hn, q, hq, s, c, ns, eq, live, small⟩ := h
  rw [eq]
  have bound := frozen ν q s c (measurable_prodMk_left (x := b) hm) live small
  exact bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ns) (zero_le a))

/-- Quantitative transfer under a uniform exponential width on the
original tail fibre, with arbitrary changing posteriors. -/
theorem covered_vanish {P Q : ℕ → Measure (B × T × R)}
    [∀ n, IsFiniteMeasure (P n)] [∀ n, IsFiniteMeasure (Q n)]
    {E : ℕ → Set (B × T × R)} {N : ℕ → ℕ} {a : ℝ} (ap : 0 < a)
    (finite : ∀ᶠ n in atTop, klDiv (P n) (Q n) ≠ ∞)
    (small : Tendsto (fun n : ℕ => (klDiv (P n) (Q n)).toReal / (n:ℝ)) atTop (𝓝 0))
    (cost : ∀ᶠ n in atTop, (N n : ℝ) ≤ exp (a * n))
    (tail : ∀ᶠ n in atTop,
      Covered (Q n) (E n) Z (N n) (ENNReal.ofReal (exp (-(2 * a * n))))) :
    Tendsto (fun n => (P n).real (E n)) atTop (𝓝 0) := by
  apply rare_event E ap finite small
  filter_upwards [cost, tail] with n hn hc
  have h := ENNReal.toReal_mono (by finiteness) (covered_bound hc)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (exp_pos _).le] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring))

end FlagRecovery.Posterior
