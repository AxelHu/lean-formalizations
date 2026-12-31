import LocalTest.Main
import ConditionalEntropy

/-! # Conditional divergence, including singular observations -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked

section Kernel

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    [StandardBorelSpace Y] (P Q : Kernel Z Y) [IsMarkovKernel P] [IsMarkovKernel Q]

theorem measured_ac : MeasurableSet {z | P z ≪ Q z} := by
  have e : {z | P z ≪ Q z} = {z | (∫⁻ y, P.rnDeriv Q z y ∂Q z) = 1} := by
    ext z
    simp only [mem_setOf_eq]
    rw [lintegral_congr_ae (Kernel.rnDeriv_eq_rnDeriv_measure (κ := P) (η := Q) (a := z))]
    constructor
    · intro h
      rw [Measure.lintegral_rnDeriv h,measure_univ]
    intro h
    apply Measure.absolutelyContinuous_iff_withDensity_rnDeriv_eq.mpr
    have he := Measure.withDensity_rnDeriv_le (P z) (Q z)
    letI := isFiniteMeasure_of_le (P z) he
    apply Measure.eq_of_le_of_measure_univ_eq he
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,h,measure_univ]
  rw [e]
  exact (Kernel.measurable_rnDeriv P Q).lintegral_kernel_prod_right'
    (κ := Q) (measurableSet_singleton 1)

theorem measured_kl : Measurable (fun z => klDiv (P z) (Q z)) := by
  classical
  let f := fun t : Z × Y => ENNReal.ofReal (klFun (P.rnDeriv Q t.1 t.2).toReal)
  have hf : Measurable f :=
    (measurable_klFun.comp (Kernel.measurable_rnDeriv P Q).ennreal_toReal).ennreal_ofReal
  have hm := hf.lintegral_kernel_prod_right' (κ := Q)
  suffices eq : (fun z => if P z ≪ Q z then ∫⁻ y, f (z,y) ∂Q z else ∞) =
      (fun z => klDiv (P z) (Q z)) by
    rw [← eq]
    exact Measurable.ite (measured_ac P Q) hm measurable_const
  funext z
  by_cases h : P z ≪ Q z
  · rw [if_pos h,klDiv_eq_lintegral_klFun_of_ac h]
    apply lintegral_congr_ae
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := P) (η := Q) (a := z)] with y hy
    simp only [f,hy]
  rw [if_neg h,klDiv_of_not_ac h]

end Kernel

section Integrated

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    [StandardBorelSpace Y] (P Q : Kernel Z Y) [IsMarkovKernel P] [IsMarkovKernel Q]

/-- The equality also holds when the joint law is singular on
a positive set of reports, or the average divergence is infinite. -/
theorem full_conditional (μ : Measure Z) [IsFiniteMeasure μ] :
    klDiv (μ ⊗ₘ P) (μ ⊗ₘ Q) = ∫⁻ z, klDiv (P z) (Q z) ∂μ := by
  by_cases h : μ ⊗ₘ P ≪ μ ⊗ₘ Q
  · exact conditional_kl h
  rw [klDiv_of_not_ac h]
  symm
  by_contra hn
  apply h
  apply Measure.absolutelyContinuous_compProd_right_iff.mpr
  filter_upwards [ae_lt_top (measured_kl P Q) hn] with z hz
  exact (klDiv_ne_top_iff.mp hz.ne).1

variable {C X : Type*} [MeasurableSpace C] [MeasurableSpace X]
    (ξ : Measure C) [IsFiniteMeasure ξ] (K : Kernel C X) [IsMarkovKernel K]

def cost (U : Kernel (C × X) Y) (F : Kernel C Y) (c : C) :=
  ∫⁻ x, klDiv (U (c,x)) (F c) ∂K c

variable (U : Kernel (C × X) Y) [IsMarkovKernel U] (F : Kernel C Y) [IsMarkovKernel F]

theorem measurable_cost : Measurable (cost K U F) :=
  (measured_kl U (F.comap Prod.fst measurable_fst)).lintegral_kernel_prod_right'

theorem conditional :
    klDiv ((ξ ⊗ₘ K) ⊗ₘ U) ((ξ ⊗ₘ K) ⊗ₘ F.comap Prod.fst measurable_fst) =
      ∫⁻ c, cost K U F c ∂ξ := by
  rw [full_conditional,Measure.lintegral_compProd
    (measured_kl U (F.comap Prod.fst measurable_fst))]
  rfl

end Integrated

section Tower

variable {Ω C X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace Y] [Nonempty Y] {r : Measure Ω} [IsProbabilityMeasure r]
    {c : Ω → C} {a : Ω → X} {v : Ω → Y}

variable (K : Kernel C X) [IsMarkovKernel K]
    (U : Kernel (C × X) Y) [IsMarkovKernel U]

def mixture := (K ⊗ₖ U).map Prod.snd

instance : IsMarkovKernel (mixture K U) := Kernel.IsMarkovKernel.map _ measurable_snd

omit [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y] in
theorem mixture_apply (b : C) {s : Set Y} (hs : MeasurableSet s) :
    mixture K U b s = ∫⁻ x, U (b,x) s ∂K b := by
  rw [mixture,Kernel.map_apply' _ measurable_snd _ hs]
  have he : (Prod.snd : X × Y → Y) ⁻¹' s = Set.univ ×ˢ s := by
    ext z
    simp
  rw [he,Kernel.compProd_apply_prod MeasurableSet.univ hs,Measure.restrict_univ]

omit [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    [IsMarkovKernel K] [IsMarkovKernel U] in
theorem project (hc : Measurable c) (ha : Measurable a) (hv : Measurable v)
    (h : r.map (fun z => ((c z,a z),v z)) = r.map c ⊗ₘ K ⊗ₘ U) :
    r.map (fun z => (c z,v z)) = r.map c ⊗ₘ mixture K U := by
  let g : (C × X) × Y → C × Y := fun z => (z.1.1,z.2)
  have hg : Measurable g := measurable_fst.fst.prodMk measurable_snd
  have he := congrArg (Measure.map g) h
  rw [Measure.map_map hg ((hc.prodMk ha).prodMk hv),
    ← Measure.compProd_assoc,Measure.map_map hg (MeasurableEquiv.measurable _)] at he
  rw [mixture,Measure.compProd_map measurable_snd]
  exact he

omit [StandardBorelSpace X] [Nonempty X] in
theorem posterior_mixture (hc : Measurable c) (ha : Measurable a) (hv : Measurable v)
    (h : r.map (fun z => ((c z,a z),v z)) = r.map c ⊗ₘ K ⊗ₘ U) :
    posterior r c v =ᵐ[r.map c] mixture K U := by
  unfold posterior
  simp only [project K U hc ha hv h]
  exact condKernel_compProd _ _

end Tower

section Posterior

variable {Ω C X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace Y] [Nonempty Y] {r : Measure Ω} [IsProbabilityMeasure r]
    {c : Ω → C} {a : Ω → X} {v : Ω → Y}

theorem read_cost (hc : Measurable c) (ha : Measurable a) (hv : Measurable v)
    (U : Kernel (C × X) Y) [IsMarkovKernel U]
    (h : r.map (fun z => ((c z,a z),v z)) = r.map (fun z => (c z,a z)) ⊗ₘ U) :
    excess r c a v = ∫⁻ b, cost (posterior r c a) U (mixture (posterior r c a) U) b ∂r.map c := by
  have hj := joint_posterior (μ := r) (v := c) ha
  unfold excess
  rw [h,hj,conditional]
  rw [hj] at h
  apply lintegral_congr_ae
  filter_upwards [posterior_mixture (posterior r c a) U hc ha hv h] with b hb
  simp only [cost,hb]

theorem self_cost (hc : Measurable c) (ha : Measurable a) :
    entropy r c a = ∫⁻ b, cost (posterior r c a)
      (Kernel.deterministic Prod.snd measurable_snd) (posterior r c a) b ∂r.map c := by
  have hj := joint_posterior (μ := r) (v := c) ha
  have he := predictive_entropy hc ha _ hj
  dsimp only at he
  rw [he,hj,conditional]

theorem posterior_cost (hc : Measurable c) (ha : Measurable a) (hv : Measurable v) :
    let U := posterior r (fun z => (c z,a z)) v
    excess r c a v = ∫⁻ b, cost (posterior r c a) U (mixture (posterior r c a) U) b ∂r.map c :=
  read_cost hc ha hv _ (joint_posterior hv)

end Posterior

end LocalTest.Masked
end
