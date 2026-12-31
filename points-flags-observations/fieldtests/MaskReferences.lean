import WalkInformation
import FibreComparison

/-! ### MaskSource -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address PairCost

namespace Mask

variable {A M T : Type*} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace T]
    [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {t : A → T}

variable {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y}

omit [StandardBorelSpace A] [Nonempty A] in
lemma first_law (p : Measure A) [IsProbabilityMeasure p] :
    (iid p).map first = p := by
  have h := congrArg Measure.snd (peel p)
  rw [Measure.snd_map_prodMk (measurable_tailSeq 1),Measure.snd_prod] at h
  simpa using h

variable [StandardBorelSpace M]

theorem first_mark (p : Measure A) [IsProbabilityMeasure p] (hm : Measurable m) :
    ⇑(posterior (iid p) (marks m) first) =ᵐ[(iid p).map (marks m)]
      ⇑((posterior p m id).comap first measurable_first) := by
  apply Kernel.ae_eq_of_compProd_eq
  rw [← joint_posterior measurable_first]
  have hi : ((iid p).map fun w ↦ (first w,tailSeq 1 w)) = p.prod (iid p) := by
    rw [← Measure.prod_swap, ← peel, Measure.map_map measurable_swap
      ((measurable_tailSeq 1).prodMk (measurable_pi_apply 0))]
    rfl
  let f := fun u : M × (ℕ → A) ↦ prepend u.1 (marks m u.2)
  have hf : Measurable f :=
    measurable_prepend.comp (measurable_fst.prodMk ((measurable_marks hm).comp measurable_snd))
  refine keep_statistic measurable_first (measurable_tailSeq 1) hi hm hf ?_
    measurable_first (ae_of_all _ fun _ ↦ rfl)
  refine ae_of_all _ fun w ↦ ?_
  funext i
  cases i <;> rfl

end Mask

end FlagRecovery.PositionTail
end

/-! ### MaskPrices -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address PairCost

namespace Mask

variable {A M T : Type*} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace T]
    [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {t : A → T}

variable {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y}

omit [StandardBorelSpace A] [Nonempty A] in
theorem first_price (p : Measure A) [IsProbabilityMeasure p] {s : Set A} (hs : MeasurableSet s)
    (C : ℝ≥0∞) : (∫⁻ w, s.indicator (fun _ ↦ C) (first w) ∂iid p) = C * p s := by
  rw [← lintegral_map (measurable_const.indicator hs) measurable_first,first_law,
    lintegral_indicator hs,setLIntegral_const]

theorem conditional_price (p : Measure A) [IsProbabilityMeasure p] (hm : Measurable m)
    {s : Set A} (hs : MeasurableSet s) (C : ℝ≥0∞) :
    (∫⁻ w, C * posterior p m id (m (first w)) s ∂iid p) = C * p s := by
  have hk := Kernel.measurable_coe (posterior p m id) hs
  have h1 : Measurable (fun a ↦ posterior p m id (m a) s) := hk.comp hm
  have h2 : Measurable (fun w ↦ posterior p m id (m (first w)) s) := h1.comp measurable_first
  rw [lintegral_const_mul C h2,
    ← lintegral_map h1 measurable_first,first_law, ← lintegral_map hk hm]
  have h := posterior_on p hm (measurable_one.indicator hs) MeasurableSet.univ
  simpa [lintegral_indicator hs] using congrArg (C * ·) h

end Mask

end FlagRecovery.PositionTail
end

/-! ### MaskReference -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address PairCost

namespace Mask

variable {A M T : Type*} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace T]
    [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {t : A → T}

variable {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y}

def report (m : A → M) (v : (ℕ → A) → Y) (w : ℕ → A) :=
  (visible m v w,first w)

def reference (p : Measure A) [IsProbabilityMeasure p] (m : A → M) (v : (ℕ → A) → Y) :=
  (iid p).map (visible m v) ⊗ₘ (posterior p m id).comap (first ∘ Prod.fst)
    (measurable_first.comp measurable_fst)

lemma reference_probe (p : Measure A) [IsProbabilityMeasure p]
    (hm : Measurable m) (hv : Measurable v)
    {f : ((ℕ → M) × Y) × A → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂reference p m v) =
      ∫⁻ w, ∫⁻ a, f (visible m v w,a) ∂posterior p m id (m (first w)) ∂iid p := by
  unfold reference
  rw [Measure.lintegral_compProd hf,lintegral_map _ (visible_measurable hm hv)]
  · rfl
  exact Measurable.lintegral_kernel_prod_right hf

variable [StandardBorelSpace M] [StandardBorelSpace Y] [Nonempty Y]

theorem cost (p : Measure A) [IsProbabilityMeasure p] (hm : Measurable m) (hv : Measurable v) :
    excess (iid p) (marks m) first v = klDiv ((iid p).map (report m v)) (reference p m v) := by
  rw [← relative_excess (measurable_marks hm) measurable_first hv]
  unfold relative given reference
  congr 1
  apply Measure.compProd_congr
  have H := first_mark p hm
  have ee : ((iid p).map (visible m v)).map Prod.fst = (iid p).map (marks m) := by
    rw [Measure.map_map measurable_fst (visible_measurable hm hv)]
    rfl
  rw [← ee] at H
  exact ae_of_ae_map measurable_fst.aemeasurable H

end Mask

end FlagRecovery.PositionTail
end

/-! ### MaskTransfer -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address PairCost

namespace Mask

variable {A M T : Type*} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace T]
    [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {t : A → T}

variable {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y}

def forget (x : ((ℕ → M × T) × Y) × A) : ((ℕ → M) × Y) × A :=
  ((Prod.fst ∘ x.1.1,x.1.2),x.2)

omit [StandardBorelSpace A] [Nonempty A] in
@[fun_prop] lemma measurable_forget :
    Measurable (forget (M := M) (T := T) (Y := Y) (A := A)) :=
  ((measurable_pi_lambda _ fun i ↦ measurable_fst.comp
    ((measurable_pi_apply i).comp measurable_fst.fst)).prodMk
    measurable_fst.snd).prodMk measurable_snd

variable [StandardBorelSpace M]

lemma compare_result (p : Measure A) [IsProbabilityMeasure p]
    (hm : Measurable m) (ht : Measurable t) {s : Set A} (hs : MeasurableSet s)
    (hc : SimpleOff m t s) (hv : Measurable v)
    {f : ((ℕ → M) × Y) × A → ℝ≥0∞} (hf : Measurable f)
    {C : ℝ≥0∞} (hb : ∀ x, f x ≤ C) :
    (∫⁻ x, f (forget x) ∂reference p (augment m t) v) ≤
      (∫⁻ x, f x ∂reference p m v) + C * p s + C * p s := by
  have hf' : Measurable (fun x ↦ f (forget (T := T) x)) := hf.comp measurable_forget
  rw [reference_probe p (measurable_augment hm ht) hv hf',reference_probe p hm hv hf]
  have he : Measurable (fun w ↦ s.indicator (fun _ ↦ C) (first w)) :=
    (measurable_const.indicator hs).comp measurable_first
  have hk : Measurable (fun w ↦ C * posterior p m id (m (first w)) s) :=
    measurable_const.mul (((Kernel.measurable_coe _ hs).comp hm).comp measurable_first)
  conv_rhs =>
    arg 1
    arg 2
    rw [← first_price p hs C]
  conv_rhs =>
    arg 2
    rw [← conditional_price p hm hs C]
  rw [← lintegral_add_right _ he, ← lintegral_add_right _ hk]
  have h₀ := compare p hm ht hs hc C
  have h₂ : (iid p).map (m ∘ first) = p.map m := by
    rw [← Measure.map_map hm measurable_first,first_law]
  rw [← h₂] at h₀
  apply lintegral_mono_ae
  filter_upwards [ae_of_ae_map (hm.comp measurable_first).aemeasurable h₀] with w hw
  exact hw (first w) rfl (fun a ↦ f (visible m v w,a))
    (hf.comp (measurable_const.prodMk measurable_id)) (fun _ ↦ hb _)

end Mask

end FlagRecovery.PositionTail
end

/-! ### MaskBound -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address PairCost

namespace Mask

variable {A M T : Type*} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace T]
    [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {t : A → T}

variable {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y}

variable [StandardBorelSpace M]

omit [StandardBorelSpace M] in
theorem probability (p : Measure A) [IsProbabilityMeasure p]
    (hm : Measurable m) (hv : Measurable v) : IsProbabilityMeasure (reference p m v) := by
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) (visible_measurable hm hv).aemeasurable
  unfold reference
  infer_instance

theorem exp_bound (p : Measure A) [IsProbabilityMeasure p]
    (hm : Measurable m) (ht : Measurable t) {s : Set A} (hs : MeasurableSet s)
    (hc : SimpleOff m t s) (hv : Measurable v)
    {f : ((ℕ → M) × Y) × A → ℝ} (hf : Measurable f)
    {K : ℝ} (hb : ∀ x, |f x| ≤ K) :
    (∫ x, exp (f (forget x)) ∂reference p (augment m t) v) ≤
      (∫ x, exp (f x) ∂reference p m v) + exp K * p.real s + exp K * p.real s := by
  haveI := probability p hm hv
  let F := fun x ↦ ENNReal.ofReal (exp (f x))
  let C := ENNReal.ofReal (exp K)
  have hF : Measurable F := hf.exp.ennreal_ofReal
  have h0 (x) : F x ≤ C :=
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ((le_abs_self _).trans (hb x)))
  have h := compare_result p hm ht hs hc hv hF h0
  have hp : C * p s ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hu : (∫⁻ x, F x ∂reference p m v) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_le_const (ae_of_all _ h0))
  have ha := ENNReal.add_ne_top.mpr ⟨hu,hp⟩
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha,hp⟩) h
  rw [ENNReal.toReal_add ha hp, ENNReal.toReal_add hu hp,ENNReal.toReal_mul] at he
  have hn : C.toReal = exp K := ENNReal.toReal_ofReal (exp_pos K).le
  rw [hn] at he
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ (exp_pos _).le) (show Measurable (fun x ↦ f (forget (T := T) x))
      from hf.comp measurable_forget).exp.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ (exp_pos _).le) hf.exp.aestronglyMeasurable]
  exact he

end Mask

end FlagRecovery.PositionTail
end
