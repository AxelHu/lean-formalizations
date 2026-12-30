import RelativeChannels
import WalkInformation

/-! ### IncrementValue -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Polygon FlagRecovery.Barrier.Address

variable {Y A G Z : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}

variable [MeasurableMul₂ G]

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z}


open FlagRecovery.PositionTail

def value (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) (g : (ℕ → A) → Z)
    (u : G) := excess (iid p) v (fun w ↦ w 0) (fun w ↦ u • g w)

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableMul₂ G] [MeasurableSMul₂ G Z] [MeasurableSpace G] in
lemma value_initial (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (g : (ℕ → A) → Z) :
    value p v g (1 : G) = excess (iid p) v (fun w ↦ w 0) g := by
  simp [value]

omit [MeasurableMul₂ G] in
lemma value_le (hv : Measurable v) (hg : Measurable g)
    (u : G) :
    value p v g u ≤ excess (iid p) v (fun w ↦ w 0) g := by
  exact post_cost hv (measurable_pi_apply 0) hg (measurable_const.smul hg)
    (measurable_const.smul measurable_snd) (ae_of_all _ fun _ ↦ rfl)

omit [MeasurableMul₂ G] in
lemma value_mul (hv : Measurable v) (hg : Measurable g) (u b : G) :
    value p v g (u*b) ≤ value p v g b := by
  exact post_cost hv (measurable_pi_apply 0) (measurable_const.smul hg)
    (measurable_const.smul hg) (measurable_const.smul measurable_snd)
    (ae_of_all _ fun _ ↦ (mul_smul u b _).symm)

omit [MeasurableMul₂ G] in
lemma value_return (hv : Measurable v) (hg : Measurable g)
    {u b : G} {f : Z → Z} (hf : Measurable f) (he : ∀ z : Z, f ((u*b) • z) = b • z) :
    value p v g (u*b) = value p v g b := by
  apply le_antisymm (value_mul hv hg u b)
  exact post_cost hv (measurable_pi_apply 0) (measurable_const.smul hg)
    (measurable_const.smul hg) (hf.comp measurable_snd) (ae_of_all _ fun w ↦ he (g w))

end FlagRecovery.Increments
end

/-! ### IncrementAverage -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Polygon FlagRecovery.Barrier.Address

variable {Y A G Z : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}

variable [MeasurableMul₂ G]

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z}


/-- The depth-n increment is a mean of one-letter informations with
a transformed target. The past word is a parameter, not an observation
conveying additional information on the remaining letters. -/
lemma gain_word (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : excess (iid p) v (fun w ↦ w 0) g ≠ ∞) (n : ℕ) :
    gain (iid p) v (fun w ↦ w 0) (tailSeq 1) g n =
      ∫⁻ t, value p v g (position L t) ∂(iid p).map (takeWord n) := by
  obtain ⟨E⟩ := record_n D hL hg he n
  let B := Fin n → A
  let H := fun t : B × (ℕ → A) ↦ position L t.1 • g t.2
  have hH : Measurable H :=
    ((measurable_position hL n).comp measurable_fst).smul (hg.comp measurable_snd)
  have hP := measurable_takeWord (A := A) n
  have hT := measurable_tailSeq (A := A) n
  haveI : IsProbabilityMeasure ((iid p).map (takeWord n)) :=
    Measure.isProbabilityMeasure_map hP.aemeasurable
  have h := condition_with hP hT D.observable D.letter (cut p n) hH
    (fun t ↦ ne_top_of_le_ne_top hi (value_le D.observable hg (position L t)))
  let Q := fun t : Y × B ↦ (t.2,E.pull t)
  let P := fun t : B × Y ↦ (E.push (t.2,t.1),t.1)
  have hQ : Measurable Q := measurable_snd.prodMk E.map_pull
  have hP' : Measurable P := (E.map_push.comp measurable_swap).prodMk measurable_fst
  unfold gain
  rw [times,track,Function.comp_id]
  refine Eq.trans ?_ h
  refine rebase (D.observable.prodMk hP) (hP.prodMk (D.observable.comp hT))
    (D.letter.comp hT) hg (hH.comp (hP.prodMk hT)) (equivariant_word he n) hQ hP' ?_ ?_
  · exact E.backward.mono fun _ hx ↦ Prod.ext rfl hx.symm
  · exact E.forward.mono fun _ hx ↦ Prod.ext hx.symm rfl

end FlagRecovery.Increments
end

/-! ### IncrementDensity -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Stopped

variable {A B Z : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z]

lemma measurable_price [StandardBorelSpace B]
    (P Q : Kernel A B) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hf : ∀ a, klDiv (P a) (Q a) ≠ ∞) :
    Measurable (fun a ↦ klDiv (P a) (Q a)) := by
  let F := fun p : A × B ↦ ENNReal.ofReal (klFun (P.rnDeriv Q p.1 p.2).toReal)
  have hF : Measurable F :=
    (measurable_klFun.comp (Kernel.measurable_rnDeriv P Q).ennreal_toReal).ennreal_ofReal
  have e : (fun a ↦ klDiv (P a) (Q a)) = fun a ↦ ∫⁻ b, F (a,b) ∂Q a := by
    funext a
    rw [klDiv_eq_lintegral_klFun_of_ac (klDiv_ne_top_iff.mp (hf a)).1]
    apply lintegral_congr_ae
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := P) (η := Q) (a := a)] with z hz
    simp only [F, hz]
  rw [e]
  exact hF.lintegral_kernel_prod_right

lemma measurable_given [StandardBorelSpace B] [StandardBorelSpace Z]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : A × Ω → B} {g : Ω → Z} (hF : Measurable F) (hg : Measurable g)
    (K : Kernel B Z) [IsMarkovKernel K] (hf : ∀ a, given μ (fun w ↦ F (a,w)) g K ≠ ∞) :
    Measurable (fun a ↦ given μ (fun w ↦ F (a,w)) g K) := by
  let P := law μ (hF.prodMk (hg.comp measurable_snd))
  let Q := law μ hF ⊗ₖ K.comap Prod.snd measurable_snd
  have hq (a) : klDiv (P a) (Q a) = given μ (fun w ↦ F (a,w)) g K := by
    unfold P Q
    rw [law_apply,Kernel.compProd_apply_eq_compProd_sectR,law_apply]
    rfl
  rw [← funext hq]
  exact measurable_price P Q (fun a ↦ (hq a).trans_ne (hf a))

end FlagRecovery.Increments
end

/-! ### IncrementMeasurable -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Polygon FlagRecovery.Barrier.Address

variable {Y A G Z : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}

variable [MeasurableMul₂ G]

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z}


open FlagRecovery.PositionTail

omit [MeasurableMul₂ G] in
lemma value_map (hv : Measurable v) (hg : Measurable g)
    (hi : excess (iid p) v (fun w ↦ w 0) g ≠ ∞) :
    Measurable (value (G := G) p v g) := by
  let F := fun t : G × (ℕ → A) ↦ (v t.2,t.1 • g t.2)
  have hF : Measurable F :=
    (hv.comp measurable_snd).prodMk (measurable_fst.smul (hg.comp measurable_snd))
  let K : Kernel (Y × Z) A :=
    (posterior (iid p) v (fun w ↦ w 0)).comap Prod.fst measurable_fst
  have hq (u : G) : given (iid p) (fun w ↦ F (u,w)) (fun w ↦ w 0) K =
      value p v g u :=
    swap_cost hv (measurable_const.smul hg) (measurable_pi_apply 0)
  rw [← funext hq]
  exact measurable_given hF (measurable_pi_apply 0) K fun u ↦
    (hq u).trans_ne (ne_top_of_le_ne_top hi (value_le hv hg u))

end FlagRecovery.Increments
end

/-! ### IncrementExpected -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Polygon FlagRecovery.Barrier.Address

variable {Y A G Z : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}

variable [MeasurableMul₂ G]

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z}


open FlagRecovery.PositionTail

def spent (p : Measure A) [IsProbabilityMeasure p]
    (v : (ℕ → A) → Y) (g : (ℕ → A) → Z) :=
  excess (iid p) v (fun w ↦ w 0) g

def stepInfo (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (g : (ℕ → A) → Z) (n : ℕ) := gain (iid p) v (fun w ↦ w 0) (tailSeq 1) g n

lemma averaged (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞) (n : ℕ) :
    stepInfo p v g n = ∫⁻ w, value p v g (productAt L n w) ∂iid p := by
  have ht := (value_map (G := G) D.observable hg hi).comp (measurable_position hL n)
  refine (gain_word D hL hg he hi n).trans ?_
  exact lintegral_map ht (measurable_takeWord n)

lemma shifting (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞) (n m : ℕ) :
    stepInfo p v g n = ∫⁻ w, value p v g (productAt L n (tailSeq m w)) ∂iid p := by
  have ha : Measurable (fun w ↦ value p v g (productAt L n w)) :=
    (value_map D.observable hg hi).comp
      ((measurable_position hL n).comp (measurable_takeWord n))
  have h := lintegral_map (μ := iid p) ha (measurable_tailSeq m)
  rw [tail_stationary] at h
  exact (averaged D hL hg he hi n).trans h

end FlagRecovery.Increments
end
