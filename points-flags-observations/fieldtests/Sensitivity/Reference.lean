import Sensitivity.Reports
import Mathlib.MeasureTheory.Integral.Prod

/-! # Changing the reference law when the mask rarely reveals a letter -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Sensitivity
open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

section Rare

variable {Ω A C Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace C] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → A} {z : Ω → Y}
    {c : Ω → C} {S : Set Ω} {K b : ℝ}
/-- Replacing a bounded integrand on a small exceptional set. -/
theorem replace_rare {f h : Ω → ℝ} (hf : Integrable f μ) (hh : Integrable h μ)
    (hS : MeasurableSet S) (h₀ : ∀ w, f w ≤ h w + K)
    (h₁ : ∀ w ∉ S, f w ≤ h w) :
    (∫ w, f w ∂μ) ≤ (∫ w, h w ∂μ) + μ.real S * K := by
  have hi := (integrable_const (μ := μ) K).indicator hS
  rw [← smul_eq_mul,← integral_indicator_const _ hS,← integral_add hh hi]
  apply integral_mono hf (hh.add hi)
  intro w
  simp only [Pi.add_apply]
  by_cases hw : w ∈ S
  · rw [indicator_of_mem hw]
    exact h₀ w
  rw [indicator_of_notMem hw,add_zero]
  exact h₁ w hw

theorem positive_mean {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : Y → ℝ} (hf : Measurable f) (h : ∀ y, 0 ≤ f y ∧ f y ≤ K) :
    0 ≤ ∫ y, f y ∂ν ∧ (∫ y, f y ∂ν) ≤ K := by
  refine ⟨integral_nonneg (fun y => (h y).1),?_⟩
  have hi := Probe.bounded ν hf (K := K) (fun y => by
    rw [abs_of_nonneg (h y).1]
    exact (h y).2)
  simpa using integral_mono hi (integrable_const (μ := ν) K) (show f ≤ fun _ => K from
    fun y => (h y).2)

omit [MeasurableSpace Ω] in
theorem abs_bound {f : Ω → ℝ} (h : ∀ w, 0 ≤ f w ∧ f w ≤ K) (w : Ω) :
    |f w| ≤ K := by
  rw [abs_of_nonneg (h w).1]
  exact (h w).2

end Rare

section Posterior

variable {Ω A C Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace C] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → A} {z : Ω → Y}
    {c : Ω → C} {S : Set Ω} {K b : ℝ}
theorem posterior_at (hc : Measurable c) (hz : Measurable z) {c₀ : C}
    (hS : MeasurableSet S) (ht : ∀ w ∉ S, c w = c₀)
    {f : Y → ℝ} (hf : Measurable f) (h : ∀ y, 0 ≤ f y ∧ f y ≤ K) :
    (∫ y, f y ∂posterior μ c z c₀) ≤ (∫ y, f y ∂μ.map z) + μ.real S * K := by
  let g (x : C) := ∫ y, f y ∂posterior μ c z x
  have hg : Measurable g := hf.stronglyMeasurable.integral_kernel.measurable
  have hb (x) : 0 ≤ g x ∧ g x ≤ K := positive_mean hf h
  have he : (∫ y, f y ∂μ.map z) = ∫ w, g (c w) ∂μ := by
    have hi := Probe.bounded ((μ.map c) ⊗ₘ posterior μ c z)
      (hf.comp measurable_snd) (fun u => abs_bound h u.2)
    have hs := Measure.integral_compProd hi
    rw [← joint_posterior hz,integral_map (hc.prodMk hz).aemeasurable
      (hf.comp measurable_snd).aestronglyMeasurable] at hs
    rw [integral_map hz.aemeasurable hf.aestronglyMeasurable]
    rw [← integral_map hc.aemeasurable hg.aestronglyMeasurable]
    exact hs
  rw [he]
  have hi := Probe.bounded μ (hg.comp hc) (fun w => abs_bound hb (c w))
  have hu := replace_rare (integrable_const (μ := μ) (g c₀)) hi hS
    (K := K) (fun w => (hb c₀).2.trans (le_add_of_nonneg_left (hb (c w)).1))
    (fun w hw => by simp only [Function.comp_apply,ht w hw,le_refl])
  simpa [Function.comp_def,g] using hu

end Posterior

section Baseline

variable {Ω A C Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace C] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → A} {z : Ω → Y}
    {c : Ω → C} {S : Set Ω} {K b : ℝ}
def independent (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → C) (a : Ω → A) (z : Ω → Y) :=
  (μ.map fun w => (c w,a w)) ⊗ₘ (posterior μ c z).comap Prod.fst measurable_fst

/-- The conditional-product law and the ordinary product law agree
asymptotically on bounded tests whenever C is asymptotically constant. -/
theorem baseline (hc : Measurable c) (ha : Measurable a) (hz : Measurable z)
    {c₀ : C} (hS : MeasurableSet S) (ht : ∀ w ∉ S, c w = c₀)
    {f : A × Y → ℝ} (hf : Measurable f) (hK : 0 ≤ K)
    (h : ∀ u, 0 ≤ f u ∧ f u ≤ K) :
    (∫ u, f (u.1.2,u.2) ∂independent μ c a z) ≤
      (∫ u, f u ∂(μ.map a).prod (μ.map z)) + 2*μ.real S*K := by
  let κ : Kernel (C × A) Y := (posterior μ c z).comap (Prod.fst : C × A → C) measurable_fst
  let G (v : C × A) := ∫ y, f (v.2,y) ∂κ v
  let H (x : A) := ∫ y, f (x,y) ∂μ.map z
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hz.aemeasurable
  have hu : Measurable (fun u : (C × A) × Y => f (u.1.2,u.2)) :=
    hf.comp (measurable_fst.snd.prodMk measurable_snd)
  have hg : Measurable G :=
    StronglyMeasurable.measurable (StronglyMeasurable.integral_kernel_prod_right
      (κ := κ) (f := fun v y => f (v.2,y)) hu.stronglyMeasurable)
  have hh : Measurable H := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hg' (v) : 0 ≤ G v ∧ G v ≤ K := positive_mean
    (hf.comp (measurable_const.prodMk measurable_id)) (fun y => h (v.2,y))
  have hh' (x) : 0 ≤ H x ∧ H x ≤ K := positive_mean
    (hf.comp (measurable_const.prodMk measurable_id)) (fun y => h (x,y))
  have ht' : (∫ u, f (u.1.2,u.2) ∂independent μ c a z) =
      (∫ w, G (c w,a w) ∂μ) := by
    unfold independent
    rw [Measure.integral_compProd (Probe.bounded _ hu (fun u => abs_bound h (u.1.2,u.2)))]
    exact integral_map (hc.prodMk ha).aemeasurable hg.aestronglyMeasurable
  have hh'' : (∫ u, f u ∂(μ.map a).prod (μ.map z)) = (∫ w, H (a w) ∂μ) := by
    rw [integral_prod _ (Probe.bounded _ hf (abs_bound h))]
    exact integral_map ha.aemeasurable hh.aestronglyMeasurable
  rw [ht',hh'']
  have hg₁ := Probe.bounded μ (hg.comp (hc.prodMk ha)) (fun w => abs_bound hg' (c w,a w))
  have hh₁ := Probe.bounded μ (hh.comp ha) (fun w => abs_bound hh' (a w))
  have hr := hh₁.add (integrable_const (μ := μ) (μ.real S*K))
  have hz' := replace_rare hg₁ hr hS (K := K)
    (fun w => (hg' (c w,a w)).2.trans (le_add_of_nonneg_left
      (add_nonneg (hh' (a w)).1 (mul_nonneg measureReal_nonneg hK)))) (by
        intro w hw
        simp only [Function.comp_apply,Pi.add_apply,G,κ,Kernel.comap_apply,ht w hw]
        exact posterior_at hc hz hS ht (hf.comp (measurable_const.prodMk measurable_id))
          (fun y => h (a w,y)))
  simp only [Pi.add_apply] at hz'
  rw [integral_add hh₁ (integrable_const _),integral_const,probReal_univ,one_smul] at hz'
  exact hz'.trans_eq (by simp only [Function.comp_apply]; ring)

end Baseline

section Dual

variable {Ω A C Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace C] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → A} {z : Ω → Y}
    {c : Ω → C} {S : Set Ω} {K b : ℝ}
/-- Lower-bound conditional information using one bounded test
against the unconditional product, plus a price for nonblank masks. -/
theorem charge_test (hc : Measurable c) (ha : Measurable a) (hz : Measurable z)
    {c₀ : C} (hS : MeasurableSet S) (ht : ∀ w ∉ S, c w = c₀)
    (hb : 0 ≤ b) (hd : excess μ c a z ≤ ENNReal.ofReal b)
    (f : A × Y → ℝ) (hf : Measurable f) (K : ℝ) (hk : ∀ u, |f u| ≤ K) :
    (∫ u, f u ∂μ.map (fun w => (a w,z w))) + 1 ≤
      b + (∫ u, exp (f u) ∂(μ.map a).prod (μ.map z)) + 2*μ.real S*exp K := by
  let F := fun u : (C × A) × Y => f (u.1.2,u.2)
  have hF : Measurable F := hf.comp (measurable_fst.snd.prodMk measurable_snd)
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (hc.prodMk ha).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) ((hc.prodMk ha).prodMk hz).aemeasurable
  unfold excess at hd
  have hh := KLTest.upper hb hd F hF K (fun u => hk (u.1.2,u.2))
  rw [integral_map ((hc.prodMk ha).prodMk hz).aemeasurable hF.aestronglyMeasurable] at hh
  rw [integral_map (ha.prodMk hz).aemeasurable hf.aestronglyMeasurable,add_assoc b]
  exact hh.trans (add_le_add_right (baseline hc ha hz hS ht hf.exp (exp_pos K).le
    (fun x => ⟨(exp_pos _).le,exp_le_exp.mpr ((le_abs_self _).trans (hk x))⟩)) b)

end Dual

end LocalTest.Masked.Sensitivity
end
