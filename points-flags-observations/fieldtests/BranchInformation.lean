import CostComparison
import LossyObservations
import RelativeDecoding
import ConditionalEntropy
import Mathlib.Probability.Kernel.CompProdEqIff
import PosteriorUpdates

/-! ### StopFamily -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory


open FlagRecovery.Decoder PairCost

variable {Ω A X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace Z] {p : Measure A} [IsProbabilityMeasure p]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

def law (μ : Measure Ω) [IsProbabilityMeasure μ] {F : A × Ω → X} (_h : Measurable F) :
    Kernel A X := (Kernel.id ×ₖ Kernel.const _ μ).map F

variable {F : A × Ω → X}

instance (h : Measurable F) : IsMarkovKernel (law μ h) := Kernel.IsMarkovKernel.map _ h

lemma law_apply (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Measurable F) (a : A) :
    law μ h a = μ.map (fun w ↦ F (a,w)) := by
  unfold law
  rw [Kernel.map_apply _ h,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
    Measure.dirac_prod,Measure.map_map h measurable_prodMk_left]
  rfl

lemma law_joint (p : Measure A) [IsProbabilityMeasure p]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Measurable F) :
    p ⊗ₘ law μ h = (p.prod μ).map fun x ↦ (x.1,F x) := by
  ext s hs
  have he := measurable_fst.prodMk h
  rw [Measure.compProd_apply hs,Measure.map_apply he hs,Measure.prod_apply (he hs)]
  refine lintegral_congr fun a ↦ ?_
  rw [law_apply μ h,Measure.map_apply
    (show Measurable (fun w ↦ F (a,w)) from h.comp measurable_prodMk_left)
    (measurable_prodMk_left hs)]
  rfl

lemma integrate [StandardBorelSpace X] (p : Measure A) [IsProbabilityMeasure p]
    (P Q : Kernel A X) [IsMarkovKernel P] [IsMarkovKernel Q] {C : A → ℝ≥0∞}
    (hc : ∀ a, C a ≠ ∞) (h : ∀ a, klDiv (P a) (Q a) ≤ C a) :
    klDiv (p ⊗ₘ P) (p ⊗ₘ Q) ≤ ∫⁻ a, C a ∂p := by
  have ha (a) : P a ≪ Q a :=
    (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top (hc a) (h a))).1
  have H : p ⊗ₘ P ≪ p ⊗ₘ Q := by
    refine Measure.AbsolutelyContinuous.mk fun s hs ht ↦ ?_
    rw [measure_eq_zero_iff_ae_notMem, Measure.ae_compProd_iff hs.compl] at ht ⊢
    filter_upwards [ht] with a h'
    exact (ha a).ae_le h'
  rw [conditional_kl H]
  exact lintegral_mono h

end FlagRecovery.Stopped
end

/-! ### StopMix -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory


open FlagRecovery.Decoder PairCost

variable {Ω A X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace Z] {p : Measure A} [IsProbabilityMeasure p]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

variable [StandardBorelSpace X] [StandardBorelSpace Z] {F : A × Ω → X} {g : Ω → Z}

/-- A branch may choose its own statistic of the independent continuation.
The reference kernel is sampled at that statistic. -/
lemma mixture [StandardBorelSpace A] [Nonempty A] [Nonempty X] [Nonempty Z]
    (p : Measure A) [IsProbabilityMeasure p] (hF : Measurable F) (hg : Measurable g)
    (K : Kernel X Z) [IsMarkovKernel K] {C : A → ℝ≥0∞}
    (hc : ∀ a, C a ≠ ∞) (h : ∀ a, given μ (fun w ↦ F (a,w)) g K ≤ C a) :
    given (p.prod μ) (fun u ↦ (u.1,F u)) (g ∘ Prod.snd) (K.comap Prod.snd measurable_snd) ≤
      ∫⁻ a, C a ∂p := by
  let P := law μ (hF.prodMk (hg.comp measurable_snd))
  let Q := law μ hF ⊗ₖ K.comap Prod.snd measurable_snd
  have hq (a) : klDiv (P a) (Q a) ≤ C a := by
    unfold P Q
    rw [law_apply,Kernel.compProd_apply_eq_compProd_sectR,law_apply]
    exact h a
  have he := integrate p P Q hc hq
  let d := (MeasurableEquiv.prodAssoc (α := A) (β := X) (γ := Z)).symm
  have H := (process (p ⊗ₘ P) (p ⊗ₘ Q) d.measurable).trans he
  unfold Q P d at H
  rw [Measure.compProd_assoc,law_joint,law_joint, Measure.map_map
    MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_fst.prodMk (hF.prodMk (hg.comp measurable_snd)))] at H
  exact H

end FlagRecovery.Stopped
end

/-! ### StopCondition -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost FlagRecovery.PositionTail

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace Z] [Nonempty Z]

variable {T : Ω → Ω} {p : Measure A} [IsProbabilityMeasure p]

omit [Nonempty Y] [StandardBorelSpace Y] [Nonempty A] [StandardBorelSpace A] in
lemma predict (ha : Measurable a) (hg : Measurable g)
    (K : Kernel Y Z) [IsMarkovKernel K]
    (h : (μ.map fun w ↦ (v w,g w)) = μ.map v ⊗ₘ K) :
    excess μ v a g =
      given μ (fun w ↦ (v w,a w)) g (K.comap Prod.fst measurable_fst) := by
  have he := Kernel.ae_eq_of_compProd_eq ((joint_posterior hg).symm.trans h)
  have hm : (μ.map fun w ↦ (v w,a w)).map Prod.fst = μ.map v :=
    Measure.fst_map_prodMk ha
  rw [← hm] at he
  unfold excess given
  rw [Measure.compProd_congr (κ := (posterior μ v g).comap Prod.fst measurable_fst)
    (η := K.comap Prod.fst measurable_fst) (ae_of_ae_map measurable_fst.aemeasurable he)]

omit [Nonempty Y] [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Z] in
lemma change_prior (hv : Measurable v) (K J : Kernel Y Z) [IsMarkovKernel K] [IsMarkovKernel J]
    (h : ∀ᵐ w ∂μ, K (v w) = J (v w)) :
    (μ.map v ⊗ₘ K) = μ.map v ⊗ₘ J := by
  ext s hs
  rw [Measure.compProd_apply hs,Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hv,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hv]
  apply lintegral_congr_ae
  filter_upwards [h] with w hw
  rw [hw]

end FlagRecovery.Stopped
end

/-! ### StopRestart -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost FlagRecovery.PositionTail

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace Z] [Nonempty Z]

variable {T : Ω → Ω} {p : Measure A} [IsProbabilityMeasure p]

variable {R : A × Ω → B}

theorem restart (D : Record μ v T a) (hi : (μ.map fun w ↦ (a w,T w)) = p.prod μ)
    (hg : Measurable g) (hR : Measurable R) {C : A → ℝ≥0∞} (hf : ∀ x, C x ≠ ∞)
    (h : ∀ x, excess μ v (fun u ↦ R (x,u)) g ≤ C x) :
    excess μ (fun w ↦ (v w,a w)) (fun w ↦ R (a w,T w)) (g ∘ T) ≤
      ∫⁻ x, C x ∂p := by
  let F := fun u : A × Ω ↦ (v u.2,R u)
  have hF : Measurable F := (D.observable.comp measurable_snd).prodMk hR
  let W := fun w ↦ (a w,F (a w,T w))
  have hW : Measurable W := D.letter.prodMk (hF.comp (D.letter.prodMk D.shift))
  let K := posterior μ v g
  let J : Kernel (A × (Y × B)) Z := K.comap (fun y ↦ y.2.1) (by fun_prop)
  have h0 := mixture p hF hg (K.comap Prod.fst measurable_fst) hf h
  rw [← hi,given,Measure.map_map
    ((measurable_fst.prodMk hF).prodMk (hg.comp measurable_snd)) (D.letter.prodMk D.shift),
    Measure.map_map (measurable_fst.prodMk hF) (D.letter.prodMk D.shift)] at h0
  have h1 : given μ W (g ∘ T) J ≤ ∫⁻ x, C x ∂p := h0
  let d := fun x : A × (Y × B) ↦ ((D.push (x.2.1,x.1),x.1),x.2.2)
  have hd : Measurable d := ((D.map_push.comp
    (measurable_snd.fst.prodMk measurable_fst)).prodMk measurable_fst).prodMk measurable_snd.snd
  have he : ∀ᵐ w ∂μ, d (W w) = ((v w,a w),R (a w,T w)) :=
    D.forward.mono fun _ hw ↦ Prod.ext (Prod.ext hw.symm rfl) rfl
  let Q := K.comap D.pull D.map_pull
  let U : Kernel ((Y × A) × B) Z := Q.comap Prod.fst measurable_fst
  have eq := change_prior hW (U.comap d hd) J <| by
    filter_upwards [D.forward,D.backward] with w h₁ h₂
    change K (D.pull (D.push (v (T w),a w),a w)) = K (v (T w))
    rw [← h₁,← h₂]
  rw [predict (show Measurable (fun w ↦ R (a w,T w)) from hR.comp (D.letter.prodMk D.shift)) (hg.comp D.shift) Q (D.next_law hg)]
  refine (drop_given hW (hg.comp D.shift) hd he U).trans ?_
  unfold given at h1 ⊢
  rw [eq]
  exact h1

end FlagRecovery.Stopped
end

/-! ### StopStep -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost FlagRecovery.PositionTail

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace Z] [Nonempty Z]

variable {T : Ω → Ω} {p : Measure A} [IsProbabilityMeasure p]

variable {H : (Y × A) × Z → Z}

/-- An independent letter chooses which continuation experiment to run. -/
theorem branch (D : Record μ v T a) (hi : (μ.map fun w ↦ (a w,T w)) = p.prod μ)
    (hg : Measurable g) (hH : Measurable H)
    (he : ∀ᵐ w ∂μ, H ((v (T w),a w),g (T w)) = g w)
    {R : A × Ω → B} (hR : Measurable R) {C : A → ℝ≥0∞} (hf : ∀ x, C x ≠ ∞)
    (h : ∀ x, excess μ v (fun u ↦ R (x,u)) g ≤ C x) :
    excess μ v (fun w ↦ (a w,R (a w,T w))) g ≤
      excess μ v a g + ∫⁻ x, C x ∂p := by
  have hr : Measurable (fun w ↦ R (a w,T w)) := hR.comp (D.letter.prodMk D.shift)
  have h₁ := restart D hi hg hR hf h
  let d := fun r : (Y × A) × Z ↦ H ((D.pull r.1,r.1.2),r.2)
  have hd : Measurable d := hH.comp (((D.map_pull.comp measurable_fst).prodMk
    measurable_fst.snd).prodMk measurable_snd)
  have ht : ∀ᵐ w ∂μ, d ((v w,a w),g (T w)) = g w := by
    filter_upwards [D.backward,he] with w h₂ h₃
    change H ((D.pull (v w,a w),a w),g (T w)) = g w
    rwa [← h₂]
  have h₀ := D.observable
  rw [swap_cost h₀ (D.letter.prodMk hr) hg,chain_cost h₀ hg D.letter hr,
    swap_cost h₀ hg D.letter,swap_cost (h₀.prodMk D.letter) hg hr]
  exact add_le_add le_rfl ((post_cost (h₀.prodMk D.letter) hr (hg.comp D.shift) hg hd ht).trans h₁)


omit [Nonempty Y] in
lemma fixed (hv : Measurable v) (hg : Measurable g) (x : B) :
    excess μ v (fun _ ↦ x) g = 0 := by
  rw [swap_cost hv measurable_const hg]
  exact klDiv_eq_zero_iff.mpr (sufficient_of_reading hv hg measurable_const
    (d := fun _ ↦ x) measurable_const (ae_of_all _ fun _ ↦ rfl))

end FlagRecovery.Stopped
end
