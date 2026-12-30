import GrowthRates
import Forecasts
import DiameterMoments
import EssentialRank
import RelativeDecoding

/-! ### IncrementOdds -/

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

open FlagRecovery.Stopped


open scoped Classical in
def disagree (z : Z × Z) := if z.1 = z.2 then (0 : ℝ≥0∞) else 1

omit [Nonempty Z] in
@[fun_prop] lemma disagree_map : Measurable (disagree (Z := Z)) := by
  exact Measurable.ite (measurable_relation measurable_fst measurable_snd)
    measurable_const measurable_const

omit [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace Z] in
lemma disagree_le (z : Z × Z) : disagree z ≤ 1 := by
  unfold disagree
  split <;> simp

def odds (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (g : (ℕ → A) → Z) (u : G) :=
  dispersion (iid p) v g (fun t ↦ disagree (u • t.2.1,u • t.2.2))

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableMul₂ G] in
lemma odds_eq (p : Measure A) [IsProbabilityMeasure p]
    (v : (ℕ → A) → Y) (g : (ℕ → A) → Z) (u : G) :
    odds p v g u = ∫⁻ t, disagree (u • t.2.1,u • t.2.2) ∂pair (iid p) v g := by
  exact (evaluate _ _ _ (disagree_map.comp ((measurable_const.smul measurable_snd.fst).prodMk
    (measurable_const.smul measurable_snd.snd)))).symm

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableMul₂ G] in
lemma odds_map (p : Measure A) [IsProbabilityMeasure p] (hv : Measurable v) (g : (ℕ → A) → Z) :
    Measurable (odds (G := G) p v g) := by
  haveI := pair_probability hv (iid p) g
  rw [show odds (G := G) p v g = fun u ↦
    ∫⁻ t, disagree (u • t.2.1,u • t.2.2) ∂pair (iid p) v g from funext (odds_eq p v g)]
  exact Measurable.lintegral_prod_right (by unfold Function.uncurry; fun_prop)

end FlagRecovery.Increments
end

/-! ### IncrementAgree -/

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

open FlagRecovery.Stopped


omit [Nonempty A] [Nonempty Y] [StandardBorelSpace A] [StandardBorelSpace Y] in
lemma flip_products (p : Measure A) [IsProbabilityMeasure p] (hv : Measurable v)
    (hL : Measurable L) (n : ℕ) (g : (ℕ → A) → Z) :
    (∫⁻ w, odds p v g (productAt L n w) ∂iid p) =
    dispersion (iid p) v g (fun t ↦ meanCost p L disagree n t.2) := by
  haveI := pair_probability hv (iid p) g
  let f : (ℕ → A) → Y × (Z × Z) → ℝ≥0∞ :=
    fun w t ↦ disagree (productAt L n w • t.2.1,productAt L n w • t.2.2)
  have h : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    have hm : Measurable (productAt L n) :=
      (measurable_position hL n).comp (measurable_takeWord n)
    fun_prop
  have hr : Measurable (fun u : Y × (Z × Z) ↦ meanCost p L disagree n u.2) :=
    h.lintegral_prod_left
  rw [← evaluate (iid p) v g hr]
  simp_rw [odds_eq p v g]
  exact lintegral_lintegral_swap h.aemeasurable

omit [Nonempty A] [Nonempty Y] [StandardBorelSpace A] [StandardBorelSpace Y] in
theorem agreement (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w)) (ha : atomic (iid p) v g) :
    Tendsto (fun n ↦ ∫⁻ w, odds p v g (productAt L n w) ∂iid p) atTop (𝓝 0) := by
  have u := intrinsic_source hL D.map_push D.observable hg D.forward D.map_pull D.backward he
  have t := atomic_limit D.observable hg disagree_map disagree_le
    (fun z ↦ by simp [disagree]) ha
  refine t.congr' (Eventually.of_forall fun n ↦ ?_)
  have e := prefix_transport u n (show Measurable (fun q : Y × (Z × Z) ↦ disagree q.2)
    from disagree_map.comp measurable_snd)
  refine Eq.trans ?_ (flip_products p D.observable hL n g).symm
  rw [track] at e
  rw [show (independent p hL D.map_push).cost (fun t ↦ disagree t.2) n =
    (fun u ↦ meanCost p L disagree n u.2) from funext (meanCost_eq p hL D.map_push disagree_map n)] at e
  exact e

end FlagRecovery.Increments
end

/-! ### IncrementPersist -/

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

variable (K : Rank G Z) {k : ℕ}

omit [Nonempty A] [Nonempty Y] [StandardBorelSpace A] [StandardBorelSpace Y] in
lemma absorbing_cost (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (g : (ℕ → A) → Z)
    (hk : ∀ j, ∀ᵐ w ∂iid p, k ≤ K.size (productAt L j w)) (n m : ℕ) :
    (∫⁻ w in {w | k < K.size (productAt L n w)}ᶜ, odds p v g (productAt L n w) ∂iid p) ≤
    (∫⁻ w, odds p v g (productAt L (n+m) w) ∂iid p) := by
  let S := {w | k < K.size (productAt L n w)}ᶜ
  have hS : MeasurableSet S := (test_size K hL k n).compl
  have h : Measurable (fun w ↦ odds p v g (productAt L n w)) :=
    (odds_map p D.observable g).comp ((measurable_position hL n).comp (measurable_takeWord n))
  rw [← lintegral_indicator hS,← tail_stationary p m,lintegral_map (h.indicator hS)
    (measurable_tailSeq m),tail_stationary]
  apply lintegral_mono_ae
  filter_upwards [hk (n+m)] with w hkm
  rw [products_split] at hkm ⊢
  by_cases hw : tailSeq m w ∈ S
  · rw [Set.indicator_of_mem hw]
    have hs : K.size (productAt L n (tailSeq m w)) ≤ k := le_of_not_gt hw
    obtain ⟨f,_,hf⟩ := K.restore _ _ (le_antisymm (K.inner _ _) (hs.trans hkm))
    rw [odds_eq,odds_eq]
    apply lintegral_mono
    intro t
    simp only [disagree]
    split
    · exact zero_le _
    · rename_i hn
      rw [if_neg (fun e ↦ hn (by simpa only [hf] using congrArg f e))]
  · rw [Set.indicator_of_notMem hw]
    exact zero_le _

end FlagRecovery.Increments
end

/-! ### IncrementZero -/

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

variable (K : Rank G Z) {k : ℕ}

omit [Nonempty A] [Nonempty Y] [StandardBorelSpace A] [StandardBorelSpace Y] in
theorem no_odds (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (ha : atomic (iid p) v g) (hk : ∀ j, ∀ᵐ w ∂iid p, k ≤ K.size (productAt L j w)) (n : ℕ) :
    ∀ᵐ w ∂iid p, K.size (productAt L n w) = k → odds p v g (productAt L n w) = 0 := by
  have ht := (agreement D hL hg he ha).comp (tendsto_add_atTop_nat n)
  have hr := ge_of_tendsto ht (Eventually.of_forall fun m ↦ by
    rw [Function.comp_apply, Nat.add_comm m n]
    exact absorbing_cost K D hL g hk n m)
  have h : Measurable (fun w ↦ odds p v g (productAt L n w)) :=
    (odds_map p D.observable g).comp ((measurable_position hL n).comp (measurable_takeWord n))
  have h' := (lintegral_eq_zero_iff h).mp (le_antisymm hr (zero_le _))
  filter_upwards [(ae_restrict_iff' (test_size K hL k n).compl).mp h'] with w hw e
  exact hw (not_lt.mpr e.le)

end FlagRecovery.Increments
end

/-! ### IncrementPoint -/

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

open FlagRecovery.Stopped


omit [Nonempty A] [Nonempty Y] [StandardBorelSpace A] [StandardBorelSpace Y] 
    [MeasurableMul₂ G] in
lemma one_point {u : G} (h : odds p v g u = 0) :
    ∀ᵐ y ∂(iid p).map v, ∃ z, (posterior (iid p) v g y).map (fun z ↦ u • z) =
      Measure.dirac z := by
  rw [odds_eq] at h
  have ht : Measurable (fun t : Y × Z × Z ↦ disagree (u • t.2.1,u • t.2.2)) := by fun_prop
  have ha : ∀ᵐ t ∂pair (iid p) v g, u • t.2.1 = u • t.2.2 := by
    filter_upwards [(lintegral_eq_zero_iff ht).mp h] with t ht'
    by_contra hne
    simp [disagree,hne] at ht'
  unfold pair at ha
  filter_upwards [Measure.ae_ae_of_ae_compProd ha] with y hy
  rw [Kernel.prod_apply] at hy
  obtain ⟨z,hz⟩ := (Measure.ae_ae_of_ae_prod hy).exists
  refine ⟨u • z,?_⟩
  have eq : (fun t ↦ u • t) =ᵐ[posterior (iid p) v g y] (fun _ ↦ u • z) :=
    hz.mono fun t ht ↦ Eq.symm ht
  rw [Measure.map_congr eq,Measure.map_const,measure_univ,one_smul]

/- The same measurable map works for every deterministic image, even
when the law of the products has no atoms. -/
omit [Nonempty A] [Nonempty Y] [StandardBorelSpace A] [StandardBorelSpace Y] 
    [MeasurableMul₂ G] in
theorem one_reader (p : Measure A) [IsProbabilityMeasure p]
    (hv : Measurable v) (hg : Measurable g) :
    ∃ d : G × Y → Z, Measurable d ∧
      ∀ u : G, odds p v g u = 0 → ∀ᵐ w ∂iid p, d (u,v w) = u • g w := by
  let post := posterior (iid p) v g
  let f := fun t : G × Z ↦ t.1 • t.2
  have hf : Measurable f := by unfold f; fun_prop
  let left : Kernel (G × Y) G := Kernel.deterministic Prod.fst measurable_fst
  let right : Kernel (G × Y) Z := post.comap Prod.snd measurable_snd
  let B : Kernel (G × Y) Z := (left ×ₖ right).map f
  haveI : IsMarkovKernel B := Kernel.IsMarkovKernel.map _ hf
  obtain ⟨d,hd,hr⟩ := read_dirac B
  refine ⟨d,hd,fun u hu ↦ ?_⟩
  have hs : Measurable (fun z : Z ↦ u • z) := by fun_prop
  apply (posterior_reading hv (hs.comp hg) (hd.comp (measurable_const.prodMk measurable_id))).mpr
  filter_upwards [one_point hu,posterior_map hv hg hs (μ := iid p)] with y hy he
  obtain ⟨z,hz⟩ := hy
  have hb : B (u,y) = Measure.dirac z := by
    unfold B left right
    rw [Kernel.map_apply _ hf,Kernel.prod_apply,Kernel.deterministic_apply,
      Kernel.comap_apply,Measure.dirac_prod,
      Measure.map_map hf (show Measurable (Prod.mk u : Z → G × Z) from measurable_const.prodMk measurable_id)]
    exact hz
  rw [he,Kernel.map_apply _ hs, hz]
  exact congrArg Measure.dirac (hr _ _ hb).symm

end FlagRecovery.Increments
end
