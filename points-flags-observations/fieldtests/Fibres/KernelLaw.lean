import Mesh.Recovery

/-! # The conditional law at a parameter and at a random prefix -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Fibres
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.CutRecovery

section Bundle

variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ξ × Ω → Y}

abbrev joint (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ξ × Ω → Y) : Kernel Ξ (Y × Ω) :=
  (Kernel.id ×ₖ Kernel.const Ξ μ).map (fun p ↦ (f p,p.2))

theorem joint_at (hf : Measurable f) (z : Ξ) :
    joint μ f z = μ.map (fun x ↦ (f (z,x),x)) := by
  rw [joint,Kernel.map_apply _ (hf.prodMk measurable_snd),Kernel.prod_apply,Kernel.id_apply,
    Kernel.const_apply,Measure.dirac_prod,Measure.map_map (hf.prodMk measurable_snd)
      (show Measurable (Prod.mk z : Ω → Ξ × Ω) from measurable_const.prodMk measurable_id)]
  rfl

theorem first_at (hf : Measurable f) (z : Ξ) :
    (joint μ f).fst z = μ.map (fun x ↦ f (z,x)) := by
  rw [Kernel.fst_apply,joint_at hf,Measure.map_map measurable_fst
    (show Measurable (fun x ↦ (f (z,x),x)) from
      (hf.comp (measurable_const.prodMk measurable_id)).prodMk measurable_id)]
  rfl

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]

/-- The reference remains a parameter throughout the disintegration.
There is no exceptional set of reference values in the kernel identity. -/
abbrev given (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ξ × Ω → Y) : Kernel (Ξ × Y) Ω :=
  (joint μ f).condKernel

theorem slice_identity (hf : Measurable f) (z : Ξ) {H : Set (Y × Ω)}
    (hH : MeasurableSet H) :
    μ {x | (f (z,x),x) ∈ H} =
      ∫⁻ y, given μ f (z,y) (Prod.mk y ⁻¹' H) ∂μ.map (fun x ↦ f (z,x)) := by
  have he := congrArg (fun K : Kernel Ξ (Y × Ω) ↦ K z H)
    (Kernel.disintegrate (joint μ f) (given μ f))
  dsimp only at he
  rw [Kernel.compProd_apply hH,first_at hf,joint_at hf,Measure.map_apply
    (show Measurable (fun x ↦ (f (z,x),x)) from
      (hf.comp (measurable_const.prodMk measurable_id)).prodMk measurable_id) hH] at he
  exact he.symm

end Bundle

section ConditionalPair

variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ξ × Ω → Y}

variable {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {R : W → Ξ}

def inquire (R : W → Ξ) (f : Ξ × Ω → Y) (x : W × Ω) :=
  (x.1,f (R x.1,x.2))

@[fun_prop] lemma inquire_m (hR : Measurable R) (hf : Measurable f) :
    Measurable (inquire R f) :=
  measurable_fst.prodMk (hf.comp ((hR.comp measurable_fst).prodMk measurable_snd))

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]

/-- Keep the full past and the value read in its chart.
A deterministic change of reference requires no density. -/
theorem conditional_pair (hR : Measurable R) (hf : Measurable f) :
    (ν.prod μ).map (fun x ↦ (inquire R f x,x.2)) =
    (ν.prod μ).map (inquire R f) ⊗ₘ (given μ f).comap (Prod.map R id) (hR.prodMap measurable_id) := by
  let K := (given μ f).comap (Prod.map R id) (hR.prodMap measurable_id)
  have hm := inquire_m hR hf
  ext H hH
  have hh : Measurable (fun x ↦ K x (Prod.mk x ⁻¹' H)) := Kernel.measurable_kernel_prodMk_left hH
  rw [Measure.map_apply (hm.prodMk measurable_snd) hH,Measure.prod_apply
    ((hm.prodMk measurable_snd) hH),Measure.compProd_apply hH,lintegral_map hh hm,
    lintegral_prod (fun a ↦ K (inquire R f a) (Prod.mk (inquire R f a) ⁻¹' H))
      (hh.comp hm).aemeasurable]
  apply lintegral_congr
  intro w
  have hu : Measurable (fun u : Y × Ω ↦ ((w,u.1),u.2)) := by fun_prop
  have hg : Measurable (fun x ↦ f (R w,x)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have he := slice_identity (μ := μ) hf (R w) (hu hH)
  have ht : Measurable (fun y ↦ given μ f (R w,y) (Prod.mk y ⁻¹'
      ((fun u : Y × Ω ↦ ((w,u.1),u.2)) ⁻¹' H))) :=
    hh.comp (show Measurable (Prod.mk w : Y → W × Y) from measurable_const.prodMk measurable_id)
  rw [lintegral_map ht hg] at he
  exact he

end ConditionalPair

section TailLaw

variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ξ × Ω → Y}

variable {W Λ : Type*} [MeasurableSpace W] [MeasurableSpace Λ] {ν : Measure W}
    [IsProbabilityMeasure ν] {P : Measure Λ} [IsProbabilityMeasure P] {R : W → Ξ}
    {g : Λ → W × Ω} {b : Λ → W × Y}
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]

theorem after_reading (hR : Measurable R) (hf : Measurable f)
    (hg : MeasurePreserving g P (ν.prod μ)) (hb : b = inquire R f ∘ g) :
    ∀ᵐ a ∂P.map b, posterior P b (Prod.snd ∘ g) a = given μ f (R a.1,a.2) := by
  let K := (given μ f).comap (Prod.map R id) (hR.prodMap measurable_id)
  change posterior P b (Prod.snd ∘ g) =ᵐ[P.map b] K
  have hm := inquire_m hR hf
  apply Kernel.ae_eq_of_compProd_eq
  have h₁ : Measurable (Prod.snd ∘ g) := measurable_snd.comp hg.measurable
  rw [← joint_posterior h₁,hb,← Measure.map_map hm hg.measurable,hg.map_eq]
  have hh := conditional_pair (ν := ν) (μ := μ) hR hf
  rw [← hh,← hg.map_eq,Measure.map_map (hm.prodMk measurable_snd) hg.measurable]
  rfl

variable [StandardBorelSpace Λ] [Nonempty Λ] [StandardBorelSpace W]

/-- Simultaneous in all measurable tail events, with the past fixed.
The observation is retained, the report cell is absent. -/
theorem transported (hR : Measurable R) (hf : Measurable f)
    (hg : MeasurePreserving g P (ν.prod μ)) (hb : b = inquire R f ∘ g) :
    ∀ᵐ a ∂P.map b, (∀ᵐ x ∂posterior P b id a, b x = a) ∧
      ∀ H : Set Ω, MeasurableSet H →
        posterior P b id a ((Prod.snd ∘ g) ⁻¹' H) = given μ f (R a.1,a.2) H := by
  have hm : Measurable b := hb ▸ (inquire_m hR hf).comp hg.measurable
  have h₁ : Measurable (Prod.snd ∘ g) := measurable_snd.comp hg.measurable
  filter_upwards [Mask.posterior_fibre P hm,after_reading hR hf hg hb,
    posterior_map (μ := P) hm measurable_id h₁] with a ha h hg'
  refine ⟨ha,fun H hH ↦ ?_⟩
  rw [← h]
  exact (Kernel.map_apply' (posterior P b id) h₁ a hH).symm.trans
    (congrArg (fun m : Measure Ω ↦ m H) hg'.symm)

end TailLaw

end Fibres
end
