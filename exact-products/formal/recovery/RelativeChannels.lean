import PosteriorConcentration
import ConditionalGains
import BranchInformation

/-! ### IncrementRecord -/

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


omit [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] in
lemma times (n : ℕ) : (tailSeq (A := A) 1)^[n] = tailSeq n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ,ih]; rfl

omit [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] in
lemma track :
    tape (tailSeq (A := A) 1) (fun w ↦ w 0) = id := by
  funext w i
  change ((tailSeq 1)^[i] w) 0 = w i
  rw [times]
  simp [tailSeq]

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
  [StandardBorelSpace Z] [Nonempty Z] [MeasurableMul₂ G] in
lemma record_n (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w)) (n : ℕ) :
    Nonempty (Record (iid p) v (tailSeq n) (takeWord n)) := by
  have u := intrinsic_source hL D.map_push D.observable hg D.forward D.map_pull D.backward he
  obtain ⟨_,E,_⟩ := prefix_motion u n
  rw [times, track, Function.comp_id] at E
  exact ⟨visible_record E⟩

omit [StandardBorelSpace A] [Nonempty A] in
lemma cut (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :
    (iid p).map (fun w ↦ (takeWord n w,tailSeq n w)) =
      ((iid p).map (takeWord n)).prod (iid p) := by
  obtain ⟨P,hP,he⟩ := split_iid p n
  have h := congrArg Measure.fst he
  rw [Measure.fst_map_prodMk (measurable_tailSeq n),Measure.fst_prod] at h
  rw [h,he]

end FlagRecovery.Increments
end

/-! ### IncrementMixture -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {Ω A X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace Z] {p : Measure A} [IsProbabilityMeasure p]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

variable [StandardBorelSpace X] [StandardBorelSpace Z] {F : A × Ω → X} {g : Ω → Z}


open FlagRecovery.Stopped

/-- Equality in the averaging step when the parameter is retained.
There is no uniform bound on the cost, only pointwise finiteness. -/
lemma family_cost (p : Measure A) [IsProbabilityMeasure p]
    (P Q : Kernel A X) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hf : ∀ a, klDiv (P a) (Q a) ≠ ∞) :
    klDiv (p ⊗ₘ P) (p ⊗ₘ Q) = ∫⁻ a, klDiv (P a) (Q a) ∂p := by
  apply conditional_kl
  refine Measure.AbsolutelyContinuous.mk fun s hs ht ↦ ?_
  rw [measure_eq_zero_iff_ae_notMem, Measure.ae_compProd_iff hs.compl] at ht ⊢
  filter_upwards [ht] with a h'
  exact (klDiv_ne_top_iff.mp (hf a)).1.ae_le h'

lemma mixture_eq [StandardBorelSpace A] [Nonempty Z] (p : Measure A)
    [IsProbabilityMeasure p] (hF : Measurable F) (hg : Measurable g)
    (K : Kernel X Z) [IsMarkovKernel K]
    (hf : ∀ a, given μ (fun w ↦ F (a,w)) g K ≠ ∞) :
    given (p.prod μ) (fun u ↦ (u.1,F u)) (g ∘ Prod.snd) (K.comap Prod.snd measurable_snd) =
      ∫⁻ a, given μ (fun w ↦ F (a,w)) g K ∂p := by
  let P := law μ (hF.prodMk (hg.comp measurable_snd))
  let Q := law μ hF ⊗ₖ K.comap Prod.snd measurable_snd
  have hq (a) : klDiv (P a) (Q a) = given μ (fun w ↦ F (a,w)) g K := by
    unfold P Q
    rw [law_apply,Kernel.compProd_apply_eq_compProd_sectR,law_apply]
    rfl
  have he := family_cost p P Q (fun a ↦ (hq a).trans_ne (hf a))
  let d := (MeasurableEquiv.prodAssoc (α := A) (β := X) (γ := Z)).symm
  have H := embed_kl d.measurableEmbedding (p ⊗ₘ P) (p ⊗ₘ Q)
  rw [he,lintegral_congr hq] at H
  unfold Q P d at H
  rw [Measure.compProd_assoc,law_joint,law_joint, Measure.map_map
    MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_fst.prodMk (hF.prodMk (hg.comp measurable_snd)))] at H
  exact H

end FlagRecovery.Increments
end

/-! ### IncrementCoordinates -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

variable {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    {u : Ω → B} {k : Ω → Z}

omit [Nonempty Y] in
lemma preserve_base (hv : Measurable v) (hu : Measurable u) (ha : Measurable a)
    (hg : Measurable g) (hk : Measurable k)
    {F : B × Z → Y × Z} (hF : Measurable F) (he : ∀ᵐ x ∂μ, F (u x,k x) = (v x,g x))
    {P : Y → B} (hP : Measurable P) (hp : ∀ᵐ x ∂μ, P (v x) = u x) :
    excess μ v a g ≤ excess μ u a k := by
  let K := posterior μ u a
  let L : Kernel (Y × Z) A := (K.comap P hP).comap Prod.fst measurable_fst
  refine (upper_given hv ha hg (K.comap P hP)).trans ?_
  refine (drop_given (hu.prodMk hk) ha hF he L).trans_eq ?_
  have eq := Stopped.change_prior (μ := μ) (hu.prodMk hk) (L.comap F hF)
    (K.comap Prod.fst measurable_fst) <| by
      filter_upwards [he,hp] with x hx hy
      change K (P (F (u x,k x)).1) = K (u x)
      rw [hx]
      exact congrArg K hy
  rw [← relative_excess hu ha hk]
  unfold given
  rw [eq]
  rfl

lemma rebase (hv : Measurable v) (hu : Measurable u) (ha : Measurable a)
    (hg : Measurable g) (hk : Measurable k) (eq : g =ᵐ[μ] k)
    {P : Y → B} {Q : B → Y} (hP : Measurable P) (hQ : Measurable Q)
    (hp : ∀ᵐ x ∂μ, P (v x) = u x) (hq : ∀ᵐ x ∂μ, Q (u x) = v x) :
    excess μ v a g = excess μ u a k := by
  apply le_antisymm
  · exact preserve_base hv hu ha hg hk (hQ.prodMap measurable_id)
      ((hq.and eq).mono fun _ h ↦ Prod.ext h.1 h.2.symm) hP hp
  · exact preserve_base hu hv ha hk hg (hP.prodMap measurable_id)
      ((hp.and eq).mono fun _ h ↦ Prod.ext h.1 h.2) hQ hq

end FlagRecovery.Increments
end

/-! ### IncrementPredict -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

open FlagRecovery.Stopped

variable {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    {b : Ω → B} {p : Measure B} [IsProbabilityMeasure p] {F : B × Ω → Z}

omit [StandardBorelSpace Y] [Nonempty Y] [Nonempty B] [StandardBorelSpace B] in
lemma new_prior (hb : Measurable b) (hT : Measurable T) (hv : Measurable v)
    (ha : Measurable a) (hi : (μ.map fun x ↦ (b x,T x)) = p.prod μ) :
    (μ.map fun x ↦ ((b x,v (T x)),a (T x))) =
      (μ.map fun x ↦ (b x,v (T x))) ⊗ₘ (posterior μ v a).comap Prod.snd measurable_snd := by
  let e := (MeasurableEquiv.prodAssoc (α := B) (β := Y) (γ := A)).symm
  have h1 : law μ ((hv.prodMk ha).comp (measurable_snd (α := B))) =
      law μ (hv.comp measurable_snd) ⊗ₖ (posterior μ v a).comap Prod.snd measurable_snd := by
    ext r s hs
    rw [Kernel.compProd_apply_eq_compProd_sectR,law_apply,law_apply]
    exact congrArg (fun m : Measure (Y × A) ↦ m s) (joint_posterior (μ := μ) (v := v) ha)
  have h := congrArg (fun k ↦ (p ⊗ₘ k).map e) h1
  dsimp only [e] at h
  rw [Measure.compProd_assoc,law_joint,law_joint,← hi,Measure.map_map (by fun_prop)
    (hb.prodMk hT),Measure.map_map (by fun_prop) (hb.prodMk hT),
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h

end FlagRecovery.Increments
end

/-! ### IncrementDisintegrate -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

open FlagRecovery.Stopped

variable {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    {b : Ω → B} {p : Measure B} [IsProbabilityMeasure p] {F : B × Ω → Z}

/-- A known independent parameter can choose the target. The posterior
of the same letter is used in all the branch experiments. -/
lemma condition_with (hb : Measurable b) (hT : Measurable T) (hv : Measurable v)
    (ha : Measurable a) (hi : (μ.map fun x ↦ (b x,T x)) = p.prod μ)
    (hF : Measurable F) (hf : ∀ r, excess μ v a (fun x ↦ F (r,x)) ≠ ∞) :
    excess μ (fun x ↦ (b x,v (T x))) (a ∘ T) (fun x ↦ F (b x,T x)) =
      ∫⁻ r, excess μ v a (fun x ↦ F (r,x)) ∂p := by
  let W := fun t : B × Ω ↦ (v t.2,F t)
  have hW : Measurable W := (hv.comp measurable_snd).prodMk hF
  let K := posterior μ v a
  let L : Kernel (Y × Z) A := K.comap Prod.fst measurable_fst
  have hg : Measurable (fun x ↦ F (b x,T x)) := hF.comp (hb.prodMk hT)
  have he (r) : given μ (fun x ↦ W (r,x)) a L = excess μ v a (fun x ↦ F (r,x)) :=
    swap_cost hv (hF.comp measurable_prodMk_left) ha
  have e := mixture_eq (μ := μ) p hW ha L (fun r ↦ (he r).trans_ne (hf r))
  rw [lintegral_congr he, ← hi, given,
    Measure.map_map ((measurable_fst.prodMk hW).prodMk (ha.comp measurable_snd))
      (hb.prodMk hT),
    Measure.map_map (measurable_fst.prodMk hW) (hb.prodMk hT)] at e
  refine (swap_cost (hb.prodMk (hv.comp hT)) (ha.comp hT) hg).trans ?_
  refine (predict hg (ha.comp hT) _ (new_prior (T := T) (a := a) (v := v) hb hT hv ha hi)).trans ?_
  let j := (MeasurableEquiv.prodAssoc (α := B) (β := Y) (γ := Z)).symm
  have h : Measurable (fun x ↦ (b x,W (b x,T x))) := hb.prodMk (hW.comp (hb.prodMk hT))
  let J : Kernel ((B × Y) × Z) A :=
    (K.comap (Prod.snd : B × Y → Y) (measurable_snd (α := B))).comap Prod.fst measurable_fst
  have hu := (hb.prodMk (hv.comp hT)).prodMk hg
  refine Eq.trans ?_ e
  apply le_antisymm
  · exact drop_given h (ha.comp hT) j.measurable (ae_of_all _ fun _ ↦ rfl) J
  · exact drop_given hu (ha.comp hT) j.symm.measurable (ae_of_all _ fun _ ↦ rfl)
      (L.comap Prod.snd measurable_snd)

end FlagRecovery.Increments
end
