import Wagers.Entropy

/-! # Conditional compensation at a proposed observation -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Wagers
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked

section Charge

variable {Y V A : Type*} [MeasurableSpace Y] [MeasurableSpace V] [MeasurableSpace A]
    [MetricSpace V] {K : Kernel Y A} [IsMarkovKernel K]
    {b L : ℝ} {f : (Y × V) × A → ℝ}

def fee (K : Kernel Y A) (f : (Y × V) × A → ℝ) (z : Y × V) :=
  ∫ a, exp (f (z,a)) ∂K z.1

lemma fee_m (K : Kernel Y A) [IsMarkovKernel K] (h : Regular f b L) :
    Measurable (fee K f) := by
  have hm : StronglyMeasurable (Function.uncurry fun z a ↦ exp (f (z,a))) :=
    h.measurable.exp.stronglyMeasurable
  exact (hm.integral_kernel_prod_right (κ := K.comap Prod.fst measurable_fst)).measurable

lemma section_int (K : Kernel Y A) [IsMarkovKernel K] (h : Regular f b L) (z : Y × V) :
    Integrable (fun a ↦ exp (f (z,a))) (K z.1) :=
  exp_int (h.measurable.comp (measurable_const.prodMk measurable_id)) (fun _ ↦ h.bound _)

lemma fee_bound (K : Kernel Y A) [IsMarkovKernel K] (h : Regular f b L) (z : Y × V) :
    |fee K f z| ≤ exp b := by
  have hn : 0 ≤ fee K f z := integral_nonneg (fun _ ↦ (exp_pos _).le)
  rw [abs_of_nonneg hn]
  exact (integral_mono (section_int K h z) (integrable_const (exp b))
    (fun a ↦ exp_le_exp.mpr (abs_le.mp (h.bound (z,a))).2)).trans_eq
      (by simp)

lemma fee_shift (K : Kernel Y A) [IsMarkovKernel K] (h : Regular f b L) (y : Y) (v v' : V) :
    fee K f (y,v) - fee K f (y,v') ≤ exp b * L * dist v v' := by
  rw [sub_le_iff_le_add']
  have hi : Integrable (fun a ↦ exp (f ((y,v'),a))) (K y) := section_int K h _
  have h₀ : (∫ a, exp (f ((y,v),a)) ∂K y) ≤
      ∫ a, exp (f ((y,v'),a)) + exp b * L * dist v v' ∂K y := by
    apply integral_mono (section_int K h (y,v)) (hi.add (integrable_const _))
    intro a
    simp only [Pi.add_apply]
    refine (exp_cost _ (abs_le.mp (h.bound _)).2 (f ((y,v'),a))).trans ?_
    rw [mul_assoc (exp b),Real.norm_eq_abs]
    have h₁ := h.compare y v' v a
    rw [dist_comm] at h₁
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (abs_sub_le_iff.mpr ⟨h₁,h.compare y v v' a⟩) (exp_pos _).le)
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] at h₀
  exact h₀

end Charge

section Credit

open LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {Y V A : Type*} [MeasurableSpace Y] [MeasurableSpace V] [MeasurableSpace A]
    [MetricSpace V] {K : Kernel Y A} [IsMarkovKernel K]
    {b L : ℝ} {f : (Y × V) × A → ℝ}

def credit (K : Kernel Y A) (f : (Y × V) × A → ℝ) (z : (Y × V) × A) :=
  f z + 1 - fee K f z.1

lemma credit_regular (K : Kernel Y A) [IsMarkovKernel K] (h : Regular f b L) :
    Regular (credit K f) (b+1+exp b) (L+exp b*L) := by
  have hb := h.cost
  have hL := h.rate
  refine ⟨(h.measurable.add measurable_const).sub ((fee_m K h).comp measurable_fst),?_,
    by positivity,by positivity,?_⟩
  · intro z
    unfold credit
    exact (abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (h.bound _) (by simp))) (fee_bound K h _))
  intro y v v' a
  have hp := fee_shift K h y v' v
  rw [dist_comm] at hp
  simp only [credit]
  linarith only [hp,h.compare y v v' a]

lemma fair (K : Kernel Y A) [IsMarkovKernel K] (h : Regular f b L) (z : Y × V) :
    (∫⁻ a, mass (credit K f (z,a)) ∂K z.1) ≤ 1 := by
  have hh := credit_regular K h
  have hi := section_int K hh z
  unfold mass
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ ↦ (exp_pos _).le))]
  apply ENNReal.ofReal_le_one.mpr
  have e (a : A) : exp (credit K f (z,a)) = exp (1-fee K f z) * exp (f (z,a)) := by
    rw [← exp_add,credit]
    congr 1
    ring
  simp only [e,integral_const_mul]
  change exp (1-fee K f z) * fee K f z ≤ 1
  rw [exp_sub,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _),one_mul,← le_div_iff₀' (exp_pos _)]
  have ha := add_one_le_exp (fee K f z-1)
  rw [sub_add_cancel,exp_sub] at ha
  exact ha

def independent (μ : Measure ((Y × V) × A)) (K : Kernel Y A) :=
  μ.fst ⊗ₘ (K.comap Prod.fst measurable_fst)

instance (μ : Measure ((Y × V) × A)) [IsProbabilityMeasure μ] (K : Kernel Y A)
    [IsMarkovKernel K] : IsProbabilityMeasure (independent μ K) := by
  unfold independent
  infer_instance

lemma mean (K : Kernel Y A) [IsMarkovKernel K] (h : Regular f b L)
    (μ : Measure ((Y × V) × A)) [IsProbabilityMeasure μ] :
    ∫ z, credit K f z ∂μ = utility μ (independent μ K) f := by
  have hi := int (ρ := μ) h.measurable h.bound
  have hj : Integrable (fun z ↦ fee K f z.1) μ :=
    int ((fee_m K h).comp measurable_fst) (fun _ ↦ fee_bound K h _)
  unfold utility credit independent
  have h₁ : Integrable (fun z ↦ f z + 1) μ := hi.add (integrable_const _)
  rw [integral_sub h₁ hj,
    integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,
    Measure.integral_compProd (exp_int h.measurable h.bound)]
  exact congrArg (_ - ·) (integral_map measurable_fst.aemeasurable
    (fee_m K h).aestronglyMeasurable).symm

end Credit

end Wagers
end
