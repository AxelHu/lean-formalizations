import WordRates
import Mathlib.Probability.Kernel.CompProdEqIff

/-! ### MaskPosterior -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

namespace Mask

variable {A M T : Type*} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace T]
    [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {t : A → T}

def augment (m : A → M) (t : A → T) (a : A) := (m a,t a)

omit [StandardBorelSpace A] [Nonempty A] in
@[fun_prop] lemma measurable_augment (hm : Measurable m) (ht : Measurable t) :
    Measurable (augment m t) := hm.prodMk ht

theorem posterior_on (p : Measure A) [IsProbabilityMeasure p]
    (hm : Measurable m) {f : A → ℝ≥0∞} (hf : Measurable f)
    {s : Set M} (hs : MeasurableSet s) :
    (∫⁻ y in s, ∫⁻ a, f a ∂posterior p m id y ∂p.map m) =
      ∫⁻ a in m ⁻¹' s, f a ∂p := by
  let F := (Prod.fst ⁻¹' s).indicator (fun x : M × A ↦ f x.2)
  have hF : Measurable F := (hf.comp measurable_snd).indicator (measurable_fst hs)
  have h := congrArg (fun μ ↦ ∫⁻ x, F x ∂μ)
    (joint_posterior (μ := p) (v := m) measurable_id)
  dsimp only at h
  rw [lintegral_map hF (hm.prodMk measurable_id),Measure.lintegral_compProd hF] at h
  rw [← lintegral_indicator hs, ← lintegral_indicator (hm hs)]
  refine Eq.trans ?_ h.symm
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ s <;> simp [F,hy]

lemma posterior_average (p : Measure A) [IsProbabilityMeasure p]
    (hm : Measurable m) (ht : Measurable t) :
    ⇑(((posterior p (augment m t) id).comap (augment m t) (measurable_augment hm ht)) ∘ₖ
      posterior p m id) =ᵐ[p.map m] ⇑(posterior p m id) := by
  apply Kernel.ae_eq_of_compProd_eq
  apply Measure.ext_prod
  intro S U hS hU
  let c := augment m t
  have hc := measurable_augment hm ht
  let J := posterior p c id
  rw [← joint_posterior measurable_id,Measure.map_apply (hm.prodMk measurable_id) (hS.prod hU),
    Measure.compProd_apply_prod hS hU]
  simp_rw [Kernel.comp_apply' _ _ _ hU]
  rw [posterior_on p hm (Kernel.measurable_coe _ hU) hS]
  change (∫⁻ a in c ⁻¹' (Prod.fst ⁻¹' S), J (c a) U ∂p) = _
  rw [← setLIntegral_map (measurable_fst hS) (Kernel.measurable_coe J hU) hc,
    ← Measure.compProd_apply_prod (measurable_fst hS) hU]
  unfold J
  rw [← joint_posterior measurable_id,
    Measure.map_apply (hc.prodMk measurable_id) ((measurable_fst hS).prod hU)]
  rfl


lemma posterior_fibre [StandardBorelSpace M] (p : Measure A) [IsProbabilityMeasure p]
    (hm : Measurable m) :
    ∀ᵐ y ∂p.map m, ∀ᵐ a ∂posterior p m id y, m a = y := by
  have h : ∀ᵐ x ∂p.map m ⊗ₘ posterior p m id, m x.2 = x.1 := by
    rw [← joint_posterior measurable_id,
      ae_map_iff (hm.prodMk measurable_id).aemeasurable
        (measurable_relation (show Measurable (fun x : M × A ↦ m x.2) from hm.comp measurable_snd)
          measurable_fst)]
    exact ae_of_all _ fun _ ↦ rfl
  exact Measure.ae_ae_of_ae_compProd h

end Mask

end FlagRecovery.PositionTail
end

/-! ### MaskCompare -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

namespace Mask

variable {A M T : Type*} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace T]
    [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {t : A → T}

/-- The extra signal is determined by the old mark off a small exceptional set.
No choice of default value needs to be measurable. -/
def SimpleOff (m : A → M) (t : A → T) (s : Set A) :=
  ∀ a a', m a = m a' → a ∉ s → a' ∉ s → t a = t a'

theorem compare [StandardBorelSpace M] (p : Measure A) [IsProbabilityMeasure p]
    (hm : Measurable m) (ht : Measurable t) {s : Set A} (hs : MeasurableSet s)
    (hc : SimpleOff m t s) (C : ℝ≥0∞) :
    ∀ᵐ y ∂p.map m, ∀ a, m a = y → ∀ f : A → ℝ≥0∞, Measurable f → (∀ x, f x ≤ C) →
      (∫⁻ x, f x ∂posterior p (augment m t) id (augment m t a)) ≤
        (∫⁻ x, f x ∂posterior p m id y) +
          s.indicator (fun _ ↦ C) a + C * posterior p m id y s := by
  filter_upwards [posterior_average p hm ht,posterior_fibre p hm] with y hy hy'
  intro a ha f hf hb
  let K := posterior p m id
  let J := posterior p (augment m t) id
  let F := fun u ↦ ∫⁻ x, f x ∂J (augment m t u)
  let E := s.indicator fun _ ↦ C
  have he : Measurable E := measurable_const.indicator hs
  have hu : ∫⁻ u, F u ∂K y = ∫⁻ x, f x ∂K y := by
    have H := Kernel.lintegral_comp (J.comap (augment m t) (measurable_augment hm ht)) K y hf
    rw [show (J.comap (augment m t) (measurable_augment hm ht) ∘ₖ K) y = K y from hy] at H
    exact H.symm
  have h0 : F a ≤ C := by
    unfold F
    exact (lintegral_mono hb).trans (by simp)
  have hav : (∫⁻ _u, F a ∂K y) ≤ ∫⁻ u, F u + E a + E u ∂K y := by
    apply lintegral_mono_ae
    filter_upwards [hy'] with u hmu
    by_cases ha' : a ∈ s
    · have : E a = C := Set.indicator_of_mem ha' _
      rw [this]
      exact h0.trans ((le_add_self).trans le_self_add)
    by_cases hu' : u ∈ s
    · have : E u = C := Set.indicator_of_mem hu' _
      rw [this]
      exact h0.trans le_add_self
    have eq : augment m t a = augment m t u :=
      Prod.ext (ha.trans hmu.symm) (hc a u (ha.trans hmu.symm) ha' hu')
    have e : F a = F u := by unfold F; rw [eq]
    exact e.le.trans (le_self_add.trans le_self_add)
  rw [lintegral_add_right _ he,lintegral_add_right _ measurable_const,hu] at hav
  simpa [E,K,lintegral_indicator hs] using hav

end Mask

end FlagRecovery.PositionTail
end
