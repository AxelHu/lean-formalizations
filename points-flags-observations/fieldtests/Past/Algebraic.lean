import Triangles.Recovery

/-! # Algebraic constraints on conditional supports -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Past
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section SupportLaw

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] {b : Ω → Y} {w : Ω → Z}

lemma conditional (hb : Measurable b) (hw : Measurable w) {p : Y × Z → Prop}
    (hp : MeasurableSet {x | p x}) (h : ∀ᵐ x ∂μ, p (b x,w x)) :
    ∀ᵐ y ∂μ.map b, ∀ᵐ z ∂posterior μ b w y, p (y,z) := by
  apply Measure.ae_ae_of_ae_compProd
  rw [← joint_posterior hw]
  exact (ae_map_iff (hb.prodMk hw).aemeasurable hp).mpr h

lemma support [TopologicalSpace Z] (hb : Measurable b) (hw : Measurable w)
    {p : Y × Z → Prop} (hp : MeasurableSet {x | p x})
    (hc : ∀ y, IsClosed {z | p (y,z)}) (h : ∀ᵐ x ∂μ, p (b x,w x)) :
    ∀ᵐ y ∂μ.map b, ∀ z ∈ (posterior μ b w y).support, p (y,z) := by
  filter_upwards [conditional hb hw hp h] with y hy
  exact fun _ hz ↦ Measure.support_subset_of_isClosed (hc y) hy hz

end SupportLaw

section Hull

open MvPolynomial
variable {Ω Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [Countable I]
    {μ : Measure Ω} [IsFiniteMeasure μ] {b : Ω → Y} {w : Ω → I → ℝ}

/-- Real points satisfying every polynomial identity valid on the given set. -/
def hull (S : Set (I → ℝ)) :=
  {z : I → ℝ | ∀ P : MvPolynomial I ℝ, (∀ v ∈ S, eval v P = 0) → eval z P = 0}

def fibre (μ : Measure Ω) [IsFiniteMeasure μ] (b : Ω → Y) (w : Ω → I → ℝ) (y : Y) :=
  hull (posterior μ b w y).support

/-- Only the graph of the zero locus must be measurable. -/
theorem relation (hb : Measurable b) (hw : Measurable w)
    (P : Y → MvPolynomial I ℝ)
    (hp : MeasurableSet {x : Y × (I → ℝ) | eval x.2 (P x.1) = 0})
    (h : ∀ᵐ x ∂μ, eval (w x) (P (b x)) = 0) :
    ∀ᵐ y ∂μ.map b, ∀ z ∈ fibre μ b w y, eval z (P y) = 0 := by
  have hc (y : Y) : IsClosed {z : I → ℝ | eval z (P y) = 0} :=
    isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  filter_upwards [support hb hw hp hc h] with y hy
  intro z hz
  exact hz _ hy

theorem rational (hb : Measurable b) (hw : Measurable w)
    (P Q : Y → MvPolynomial I ℝ)
    (hp : Measurable fun x : Y × (I → ℝ) ↦ eval x.2 (P x.1))
    (hq : Measurable fun x : Y × (I → ℝ) ↦ eval x.2 (Q x.1))
    {r : Y → ℝ} (hr : Measurable r)
    (h : ∀ᵐ x ∂μ, eval (w x) (P (b x)) = r (b x) * eval (w x) (Q (b x))) :
    ∀ᵐ y ∂μ.map b, ∀ z ∈ fibre μ b w y, eval z (P y) = r y * eval z (Q y) := by
  have hg := relation (μ := μ) hb hw (fun y ↦ P y - C (r y) * Q y)
  simp only [map_sub,map_mul,eval_C,sub_eq_zero] at hg
  exact hg (measurableSet_eq_fun hp ((hr.comp measurable_fst).mul hq)) h

end Hull

section Test

open MvPolynomial
variable {Ω Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [Countable I]
    {μ : Measure Ω} [IsFiniteMeasure μ] {b : Ω → Y} {w : Ω → I → ℝ}

/-- The witnessing sets may depend on the coordinate. No measurable
choice of either witness is used. -/
def Varies (μ : Measure Ω) [IsFiniteMeasure μ] (b : Ω → Y) (w : Ω → I → ℝ) (i : I) :=
  ∃ᶠ y in ae (μ.map b), ∃ z ∈ fibre μ b w y, ∃ t ∈ fibre μ b w y, z i ≠ t i

theorem unreadable {i : I} (hb : Measurable b) (hw : Measurable w) (h : Varies μ b w i) :
    ¬∃ r : Y → ℝ, Measurable r ∧ ∀ᵐ x ∂μ, r (b x) = w x i := by
  rintro ⟨r,hr,he⟩
  have hp := rational (μ := μ) hb hw (fun _ ↦ X i) (fun _ ↦ (1 : MvPolynomial I ℝ))
    (by
      simp only [eval_X]
      exact (measurable_pi_apply i).comp measurable_snd)
    (by simp only [map_one]; exact measurable_const) hr
    (he.mono fun _ hx ↦ by rw [eval_X,map_one,mul_one,hx])
  simp only [eval_X,map_one,mul_one] at hp
  obtain ⟨y,⟨z,hz,t,ht,hn⟩,hy⟩ := (Frequently.and_eventually h hp).exists
  exact hn ((hy _ hz).trans (hy _ ht).symm)

theorem varies_of_full (i : I) (h : ∃ᶠ y in ae (μ.map b), fibre μ b w y = univ) :
    Varies μ b w i := by
  refine h.mono fun y hy ↦ ⟨fun _ ↦ 0,?_,fun _ ↦ 1,?_,zero_ne_one⟩ <;> rw [hy] <;> trivial

end Test

end Past
end
