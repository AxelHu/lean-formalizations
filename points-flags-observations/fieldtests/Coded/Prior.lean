import Masked.Cells
import Masked.Accounts

/-! # Separate reference laws on each fibre -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

section Prior

namespace ListCost

variable {Ω X B : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace B] [Nonempty B]
    {r : Measure Ω} [IsProbabilityMeasure r] {c : Ω → B} {a : Ω → X}

omit [Nonempty X] in
theorem measurable_atom (μ : Measure X) [IsProbabilityMeasure μ] :
    Measurable fun x => klDiv (Measure.dirac x) μ := by
  simpa only [Kernel.deterministic_apply,Kernel.const_apply,id_eq] using
    measured_kl (Kernel.deterministic (id : X → X) measurable_id) (Kernel.const _ μ)

theorem charge (hc : Measurable c) (ha : Measurable a) (K : Kernel B X) [IsMarkovKernel K] :
    entropy r c a ≤ ∫⁻ z, klDiv (Measure.dirac (a z)) (K (c z)) ∂r := by
  let h := hc.prodMk ha
  let U : Kernel (B × X) X := Kernel.deterministic (Prod.snd : B × X → X) measurable_snd
  let V : Kernel (B × X) X := K.comap (Prod.fst : B × X → B) measurable_fst
  have hb := post_cost (μ := r) hc ha h ha measurable_snd.snd (ae_of_all _ fun _ => rfl)
  have e := refine_factor (μ := r) (v := c) h ha measurable_fst (ae_of_all _ fun _ => rfl) K
  rw [given_gap h] at e
  have e1 : entropy r c a ≤ given r (fun z => (c z,a z)) a V :=
    hb.trans (le_add_self.trans_eq e.symm)
  have hx : r.map (fun z => ((c z,a z),a z)) = r.map (fun z => (c z,a z)) ⊗ₘ U := by
    rw [Measure.compProd_deterministic,Measure.map_map (show Measurable (fun z : B × X => (z,z.2)) from measurable_id.prodMk measurable_snd) h]
    rfl
  rw [given,hx,full_conditional,lintegral_map (measured_kl U V) h] at e1
  simpa only [U,V,Kernel.deterministic_apply,Kernel.comap_apply] using e1

theorem compare (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∫⁻ x, klDiv (Measure.dirac x) μ ∂μ) ≤ ∫⁻ x, klDiv (Measure.dirac x) ν ∂μ := by
  have hm : Measurable (fun _ : X => ()) := measurable_const
  have e := charge (r := μ) hm measurable_id (Kernel.const _ ν)
  rw [self_cost hm measurable_id,lintegral_map (measurable_cost _ _ _) hm] at e
  simpa only [cost,singleton_posterior measurable_id hm,Measure.map_id,Kernel.const_apply,
    Kernel.deterministic_apply,id_eq,lintegral_const,measure_univ,mul_one] using e

end ListCost

end Prior

section Pointwise

namespace ListCost

variable {Ω X B : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace B] [Nonempty B]
    {r : Measure Ω} [IsProbabilityMeasure r] {c : Ω → B} {a : Ω → X}
    [StandardBorelSpace Ω] [Nonempty Ω] {S : Set Ω} {L : Ω → ℝ}

omit [Nonempty B] in
/-- Reference laws may be chosen separately on each fibre. Neither a
measurable choice of the laws nor a countable output alphabet is needed. -/
theorem pointwise (hc : Measurable c) (ha : Measurable a) (hL : Measurable L)
    (hS : MeasurableSet S) (h : ∀ᵐ w ∂r, w ∈ S)
    (q : ∀ b, ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ∀ w ∈ S, c w = b →
      ENNReal.ofReal (exp (-L w)) ≤ ν {a w}) :
    entropy r c a ≤ ∫⁻ w, ENNReal.ofReal (L w) ∂r := by
  have hEq : MeasurableSet {z : B × Ω | c z.2 = z.1} := by
    have e := measurableEmbedding_embeddingReal B
    simpa only [Function.comp_apply,e.injective.eq_iff] using measurableSet_eq_fun
      (e.measurable.comp (hc.comp (measurable_snd (α := B)))) (e.measurable.comp measurable_fst)
  have hr : ∀ᵐ z ∂r.map c ⊗ₘ posterior r c id, z.2 ∈ S ∧ c z.2 = z.1 := by
    rw [← joint_posterior measurable_id]
    apply (ae_map_iff (hc.prodMk measurable_id).aemeasurable
      ((measurable_snd hS).inter hEq)).mpr
    filter_upwards [h] with w hw using ⟨hw,rfl⟩
  have hm := posterior_on r hc hL.ennreal_ofReal MeasurableSet.univ
  simp only [Measure.restrict_univ,preimage_univ] at hm
  rw [self_cost hc ha,← hm]
  apply lintegral_mono_ae
  filter_upwards [posterior_map (μ := r) hc measurable_id ha,Measure.ae_ae_of_ae_compProd hr]
    with b hb h'
  obtain ⟨ν,hν,hq⟩ := q b
  simp only [Function.comp_id,Kernel.map_apply _ ha] at hb
  unfold cost
  simp only [Kernel.deterministic_apply,hb]
  haveI := Measure.isProbabilityMeasure_map (μ := posterior r c id b) ha.aemeasurable
  apply (compare _ ν).trans
  rw [lintegral_map (measurable_atom ν) ha]
  apply lintegral_mono_ae
  filter_upwards [h'] with w hw
  exact atom_upper (hq w hw.1 hw.2)

end ListCost

end Pointwise

section Uniform

namespace ListCost

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Nonempty X] {F : Finset X} {b : ℝ}

theorem finite (F : Finset X) (h : (F.card:ℝ) ≤ exp b) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ∀ x ∈ F, ENNReal.ofReal (exp (-b)) ≤ ν {x} := by
  classical
  by_cases he : F.Nonempty
  · have hc := Finset.card_ne_zero.mpr he
    let ν := (F.card:ℝ≥0∞)⁻¹ • ∑ x ∈ F, Measure.dirac x
    refine ⟨ν,⟨?_⟩,?_⟩
    · simp [ν,Measure.finset_sum_apply,nsmul_eq_mul,ENNReal.inv_mul_cancel (by exact_mod_cast hc)
        (ENNReal.natCast_ne_top F.card)]
    intro x hx
    have hc' : 0 < (F.card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr he)
    have h1 := ENNReal.ofReal_le_ofReal (inv_anti₀ hc' h)
    rw [ENNReal.ofReal_inv_of_pos hc',ENNReal.ofReal_natCast] at h1
    simpa [ν,Measure.finset_sum_apply,hx,exp_neg] using h1
  exact ⟨Measure.dirac (Classical.arbitrary X),inferInstance,fun x hx => (he ⟨x,hx⟩).elim⟩

end ListCost

end Uniform

end LocalTest.Masked
end
