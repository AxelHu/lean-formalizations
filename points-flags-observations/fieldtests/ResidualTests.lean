import ConditionalPairs
import WordRates
import RelativeDecoding
import BinaryExperiments
import ProductRates

/-! ### DecoderZero -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

open PairCost FlagRecovery.Barrier.Address

variable {Ω A S Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Z] [Nonempty Z]

/-- A conditional zero test which never subtracts two infinite information values. -/
theorem Step.zero_test {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω}
    {a : Ω → A} {v : Ω → Y} {g : Ω → Z} (D : Step μ v g T a)
    (hc : ∃ G : Y × (ℕ → A) → Z, Measurable G ∧ ∀ᵐ x ∂μ, G (v x, tape T a x) = g x) :
    excess μ v a g = 0 ↔ ∃ d : Y → Z, Measurable d ∧ ∀ᵐ x ∂μ, d (v x) = g x := by
  rw [excess, klDiv_eq_zero_iff]
  constructor
  · exact fun h ↦ decode_prediction D.hv (measurable_tape D.hT D.ha) _
      (D.independence h) hc
  · rintro ⟨d, hd, h⟩
    exact sufficient_of_reading D.hv D.ha D.hg hd h

variable {ν : Measure S} [IsProbabilityMeasure ν] {p : Measure A} [IsProbabilityMeasure p]
    {R : S × A → S} {v : S × (ℕ → A) → Y} {g : S × (ℕ → A) → Z}
    {H : (Y × A) × Z → Z}

def Chart.refineStep (D : Chart ν p R v) (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (hg : Measurable g) (hH : Measurable H)
    (he : ∀ᵐ x ∂ν.prod (iid p), H ((v (walk R x), letter x), g (walk R x)) = g x) :
    Step (ν.prod (iid p)) v g (walk R) letter where
  hv := D.observable
  hg := hg
  ha := measurable_letter
  hT := measurable_walk hR
  fresh := fresh_seed ν p hR hs (D.observable.prodMk hg) (D.map_read.comp measurable_fst) D.seed
  push := fun q ↦ (D.push (q.1.1,q.2), H ((q.1.1,q.2), q.1.2))
  push_measurable := by have := D.map_push; fun_prop
  forward := by
    filter_upwards [D.forward, he] with x hx hx'
    exact Prod.ext hx hx'.symm
  pull := D.pull
  pull_measurable := D.map_pull
  backward := D.backward

theorem Chart.recover (D : Chart ν p R v) (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (hg : Measurable g) (hH : Measurable H)
    (he : ∀ᵐ x ∂ν.prod (iid p), H ((v (walk R x), letter x), g (walk R x)) = g x) :
    excess (ν.prod (iid p)) v letter g = 0 ↔
    ∀ᵐ y ∂(ν.prod (iid p)).map v, ∃ z, posterior (ν.prod (iid p)) v g y = Measure.dirac z := by
  rw [dirac_iff D.observable hg]
  refine (D.refineStep hR hs hg hH he).zero_test ?_
  refine ⟨fun q ↦ g (D.read q.1, q.2),
    hg.comp ((D.map_read.comp measurable_fst).prodMk measurable_snd), ?_⟩
  filter_upwards [D.seed] with x hx
  simp only [hx, tape_walk, Prod.mk.eta]

end FlagRecovery.Decoder
end

/-! ### DecoderRetain -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω Y X Z K : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace Z] [MeasurableSpace K] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Y} {w : Ω → X} {g : Ω → Z}

/-- Conditional independence in the direction needed for predicting a target
from an observed statistic and the original data. -/
theorem turn_around (hv : Measurable v) (hw : Measurable w) (hg : Measurable g)
    (κ : Kernel Y X) [IsMarkovKernel κ]
    (h : (μ.map fun x ↦ ((v x,g x),w x)) =
      (μ.map fun x ↦ (v x,g x)) ⊗ₘ κ.comap Prod.fst measurable_fst) :
    (μ.map fun x ↦ ((v x,w x),g x)) = (μ.map fun x ↦ (v x,w x)) ⊗ₘ
      (posterior μ v g).comap Prod.fst measurable_fst := by
  rw [joint_posterior (v := v) hg] at h
  have he := congrArg (Measure.map flipLast) h
  rw [Measure.map_map measurable_flipLast ((hv.prodMk hg).prodMk hw), exchange] at he
  have h0 := congrArg Measure.fst he
  change (μ.map fun x ↦ ((v x,w x),g x)).fst =
    ((μ.map v ⊗ₘ κ) ⊗ₘ (posterior μ v g).comap Prod.fst measurable_fst).fst at h0
  rw [Measure.fst_map_prodMk hg, Measure.fst_compProd] at h0
  rw [h0]
  exact he

variable [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace K] {k : X → K}

theorem retain_cost (hv : Measurable v) (hw : Measurable w) (hg : Measurable g)
    (hk : Measurable k) (κ : Kernel (Y × K) X) [IsMarkovKernel κ]
    (h : (μ.map fun x ↦ (((v x,k (w x)),g x),w x)) =
      (μ.map fun x ↦ ((v x,k (w x)),g x)) ⊗ₘ κ.comap Prod.fst measurable_fst) :
    excess μ v w g = excess μ v (k ∘ w) g := by
  let r := fun x ↦ (v x,k (w x))
  have hr : Measurable r := hv.prodMk (hk.comp hw)
  let P := posterior μ r g
  let Q : Kernel (Y × K) Z := (posterior μ v g).comap Prod.fst measurable_fst
  let t := fun p : Y × X ↦ (p.1,k p.2)
  have ht : Measurable t := by unfold t; fun_prop
  let f := fun p : (Y × K) × X ↦ (p.1.1,p.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hj := turn_around hr hw hg κ h
  have hm := change_record (μ.map fun x ↦ (r x,w x)) (P.comap t ht) hf
  have hh : (μ.map fun x ↦ (r x,w x)) ⊗ₘ (P.comap t ht).comap f hf =
      (μ.map fun x ↦ (r x,w x)) ⊗ₘ P.comap Prod.fst measurable_fst := by
    apply Measure.compProd_congr
    have he : ∀ᵐ x ∂μ.map (fun x ↦ (r x,w x)), t (f x) = x.1 := by
      rw [ae_map_iff (hr.prodMk hw).aemeasurable
        (measurable_relation (show Measurable (fun x ↦ t (f x)) from ht.comp hf) measurable_fst)]
      exact ae_of_all _ fun _ ↦ rfl
    filter_upwards [he] with x hx
    simp only [Kernel.comap_apply, hx]
  unfold P at hh hm
  rw [hh, ← hj, Measure.map_map (by fun_prop) ((hr.prodMk hw).prodMk hg),
    Measure.map_map hf (hr.prodMk hw)] at hm
  have hp : (μ.map fun x ↦ ((v x,w x),g x)) =
      (μ.map fun x ↦ (v x,w x)) ⊗ₘ P.comap t ht := hm
  have e := pull_cost (μ.map fun x ↦ (v x,w x)) ht P Q
  rw [Measure.map_map ht (hv.prodMk hw)] at e
  have hb : μ.map (t ∘ fun x ↦ (v x,w x)) ⊗ₘ P = μ.map fun x ↦ (r x,g x) :=
    (joint_posterior hg).symm
  rw [hb] at e
  unfold excess
  rw [hp]
  exact e

end PairCost

end FlagRecovery.Decoder
end

/-! ### DecoderKeep -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω Y X U C : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace C] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace C] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : Measure X} [IsFiniteMeasure P] {Q : Measure U} [IsFiniteMeasure Q]
    {w : Ω → X} {u : Ω → U} {c : X → C} {v : Ω → Y}

/-- A statistic of an independent input remains sufficient after any
postprocessing with fresh randomness which still reveals that statistic. -/
theorem keep_statistic (hw : Measurable w) (hu : Measurable u)
    (hi : (μ.map fun x ↦ (w x,u x)) = P.prod Q) (hc : Measurable c)
    {f : C × U → Y} (hf : Measurable f) (he : ∀ᵐ x ∂μ, f (c (w x),u x) = v x)
    {b : Y → C} (hb : Measurable b) (hr : ∀ᵐ x ∂μ, b (v x) = c (w x)) :
    (μ.map fun x ↦ (v x,w x)) = μ.map v ⊗ₘ (posterior P c id).comap b hb := by
  have hswap : (μ.map fun x ↦ (u x,w x)) = Q.prod P := by
    rw [← Measure.prod_swap, ← hi, Measure.map_map measurable_swap (hw.prodMk hu)]
    rfl
  have ht := independent_tail hu hw hswap hc
  let s := fun x ↦ (c (w x), u x)
  have hs : Measurable s := (hc.comp hw).prodMk hu
  let K := posterior P c id
  have hK : μ.map s ⊗ₘ (K.comap b hb).comap f hf =
      μ.map s ⊗ₘ K.comap Prod.fst measurable_fst := by
    apply Measure.compProd_congr
    have h0 : ∀ᵐ p ∂μ.map s, b (f p) = p.1 := by
      rw [ae_map_iff hs.aemeasurable (measurable_relation (show Measurable (fun p ↦ b (f p)) from hb.comp hf) measurable_fst)]
      filter_upwards [he,hr] with x hx hr'
      exact (congrArg b hx).trans hr'
    filter_upwards [h0] with p hp
    simp only [Kernel.comap_apply,hp]
  have H := change_record (μ.map s) (K.comap b hb) hf
  have eq : (μ.map fun x ↦ (s x,w x)) = μ.map s ⊗ₘ K.comap Prod.fst measurable_fst := ht
  rw [hK, ← eq, Measure.map_map (by fun_prop) (hs.prodMk hw), Measure.map_map hf hs,
    Measure.map_congr (show f ∘ s =ᵐ[μ] v from he)] at H
  refine Eq.trans ?_ H
  exact Measure.map_congr (he.mono fun _ hx ↦ Prod.ext hx.symm rfl)

end PairCost

end FlagRecovery.Decoder
end

/-! ### DecoderExcess -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

open PairCost FlagRecovery.Barrier.Address

variable {S A M G Y Z : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace G]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M]
    [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    [Monoid G] [StandardBorelSpace G] [MeasurableMul₂ G]
    [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {ν : Measure S} [IsProbabilityMeasure ν]
    {m : A → M} {L : A → G} {v : S × (ℕ → A) → Y} {b : Y → S × (ℕ → M)}
    {g : (ℕ → A) → Z} {read : (S × (ℕ → M)) × Z → Y}

/-- Relative to a further observation of the target, the exact product is
still sufficient. Neither the mark entropy nor the information carried by
this observation has to be finite. -/
theorem product_excess (hv : Measurable v) (hm : Measurable m) (hb : Measurable b)
    (base : ∀ᵐ x ∂ν.prod (iid p), b (v x) = marked m x) (hL : Measurable L)
    (hg : Measurable g) (hq : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hr : Measurable read) (he : ∀ᵐ x ∂ν.prod (iid p), read (marked m x,g x.2) = v x)
    (n : ℕ) :
    excess (ν.prod (iid p)) v (fun x ↦ takeWord n x.2) (g ∘ Prod.snd) =
    excess (ν.prod (iid p)) v (fun x ↦ position L (takeWord n x.2)) (g ∘ Prod.snd) := by
  obtain ⟨P,hP,hi⟩ := split_seed ν p n
  let w := fun x : S × (ℕ → A) ↦ takeWord n x.2
  let u := fun x : S × (ℕ → A) ↦ (x.1,tailSeq n x.2)
  have hw : Measurable w := (measurable_takeWord n).comp measurable_snd
  have hu : Measurable u := measurable_fst.prodMk ((measurable_tailSeq n).comp measurable_snd)
  let k := position (n := n) L
  have hk : Measurable k := measurable_position hL n
  let c := fun r : Fin n → A ↦ (m ∘ r,k r)
  have hc : Measurable c :=
    (measurable_pi_lambda _ fun j ↦ hm.comp (measurable_pi_apply j)).prodMk hk
  let d := fun r : Y × G ↦ (takeWord n (b r.1).2,r.2)
  have hd : Measurable d := by have := measurable_takeWord (A := M) n; unfold d; fun_prop
  let K := (posterior P c id).comap d hd
  let l := fun r : ((Fin n → M) × G) × (S × (ℕ → A)) ↦
    glueMarks id n (r.1.1,marked m r.2)
  have hl : Measurable l := (measurable_glue measurable_id n).comp
    ((measurable_fst.comp measurable_fst).prodMk ((measurable_marked hm).comp measurable_snd))
  let z := fun r : ((Fin n → M) × G) × (S × (ℕ → A)) ↦ r.1.2 • g r.2.2
  have hz : Measurable z := by unfold z; fun_prop
  let f := fun r : ((Fin n → M) × G) × (S × (ℕ → A)) ↦ ((read (l r,z r),r.1.2),z r)
  have hf : Measurable f := by unfold f; fun_prop
  have hg' : Measurable (g ∘ (Prod.snd : S × (ℕ → A) → _)) := hg.comp measurable_snd
  refine retain_cost hv hw hg' hk K ?_
  have h1 : ∀ᵐ x ∂ν.prod (iid p), f (c (w x),u x) = ((v x,k (w x)),g x.2) := by
    have ht := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := iid p)).ae
      (equivariant_word hq n)
    filter_upwards [ht,he] with x hx hx'
    have h0 : l (c (w x),u x) = marked m x := glue_actual m n x
    have h2 : z (c (w x),u x) = g x.2 := hx.symm
    simp only [f,h0,h2,hx']
    rfl
  have h2 : ∀ᵐ x ∂ν.prod (iid p), d (v x,k (w x)) = c (w x) := by
    filter_upwards [base] with x hx
    unfold d
    rw [hx]
    rfl
  have h3 : ∀ᵐ x ∂ν.prod (iid p), (d ∘ Prod.fst) ((v x,k (w x)),g x.2) = c (w x) := h2
  exact keep_statistic hw hu hi hc hf h1 (hd.comp measurable_fst) h3

end FlagRecovery.Decoder
end

/-! ### DecoderAdjoin -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

open PairCost FlagRecovery.Barrier.Address

variable {S A M G Y Z : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace G]
    [Group G] [MeasurableInv G]
    [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {ν : Measure S} [IsProbabilityMeasure ν]
    {m : A → M} {L : A → G} {v : S × (ℕ → A) → Y} {b : Y → S × (ℕ → M)}
    {g : (ℕ → A) → Z} {read : (S × (ℕ → M)) × Z → Y}

variable {R : S × A → S}

def Chart.adjoin (D : Chart ν p R v) (hL : Measurable L) (hg : Measurable g)
    (hq : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w)) :
    Chart ν p R (fun x ↦ (v x,g x.2)) where
  observable := D.observable.prodMk (hg.comp measurable_snd)
  read := D.read ∘ Prod.fst
  map_read := D.map_read.comp measurable_fst
  seed := D.seed
  push := fun q ↦ (D.push (q.1.1,q.2), L q.2 • q.1.2)
  map_push := by have := D.map_push; fun_prop
  forward := by
    filter_upwards [D.forward, Measure.quasiMeasurePreserving_snd.ae hq] with x hx ht
    exact Prod.ext hx ht
  pull := fun q ↦ (D.pull (q.1.1,q.2), (L q.2)⁻¹ • q.1.2)
  map_pull := by have := D.map_pull; fun_prop
  backward := by
    filter_upwards [D.backward, Measure.quasiMeasurePreserving_snd.ae hq] with x hx ht
    refine Prod.ext hx ?_
    change g (tailSeq 1 x.2) = (L (x.2 0))⁻¹ • g x.2
    rw [ht, inv_smul_smul]

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M]
    [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    [StandardBorelSpace G] [MeasurableMul₂ G]

/-- Exact, unquantized product information about the entire coding target
relative to a chart of it. Nothing is subtracted in this formula. -/
theorem Chart.residual (D : Chart ν p R v) (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (hm : Measurable m) (hb : Measurable b)
    (base : ∀ᵐ x ∂ν.prod (iid p), b (v x) = marked m x) (hL : Measurable L)
    (hg : Measurable g) (hq : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hr : Measurable read) (he : ∀ᵐ x ∂ν.prod (iid p), read (marked m x,g x.2) = v x)
    (n : ℕ) :
    excess (ν.prod (iid p)) v (fun x ↦ position L (takeWord n x.2)) (g ∘ Prod.snd) =
      n • excess (ν.prod (iid p)) v letter (g ∘ Prod.snd) := by
  rw [← product_excess D.observable hm hb base hL hg hq hr he n]
  have H := prefix_excess (D.record hR hs) ((D.adjoin hL hg hq).record hR hs)
    (show Measurable (fun x : S × (ℕ → A) ↦ g x.2) from hg.comp measurable_snd) n
  have ht : tape (walk R) letter = (Prod.snd : S × (ℕ → A) → ℕ → A) :=
    funext (tape_walk R)
  rw [ht] at H
  exact H

end FlagRecovery.Decoder
end

/-! ### DecoderTest -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

open PairCost FlagRecovery.Barrier.Address

variable {S A M G Y Z : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace G]
    [Group G] [MeasurableInv G]
    [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {ν : Measure S} [IsProbabilityMeasure ν]
    {m : A → M} {L : A → G} {v : S × (ℕ → A) → Y} {b : Y → S × (ℕ → M)}
    {g : (ℕ → A) → Z} {read : (S × (ℕ → M)) × Z → Y}

variable {R : S × A → S}

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M]
    [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    [StandardBorelSpace G] [MeasurableMul₂ G]

/-- One nonempty exact-product test characterizes recovery of the target.
Even if the visible observation has infinite information, only the residual
conditional mutual information is tested. -/
theorem Chart.exact_test (D : Chart ν p R v) (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (hm : Measurable m) (hb : Measurable b)
    (base : ∀ᵐ x ∂ν.prod (iid p), b (v x) = marked m x) (hL : Measurable L)
    (hg : Measurable g) (hq : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hr : Measurable read) (he : ∀ᵐ x ∂ν.prod (iid p), read (marked m x,g x.2) = v x)
    {n : ℕ} (hn : n ≠ 0) :
    excess (ν.prod (iid p)) v (fun x ↦ position L (takeWord n x.2)) (g ∘ Prod.snd) = 0 ↔
    ∀ᵐ y ∂(ν.prod (iid p)).map v, ∃ z,
      posterior (ν.prod (iid p)) v (g ∘ Prod.snd) y = Measure.dirac z := by
  let H := fun t : (Y × A) × Z ↦ L t.1.2 • t.2
  have hH : Measurable H := by unfold H; fun_prop
  have hg' : Measurable (g ∘ (Prod.snd : S × (ℕ → A) → _)) := hg.comp measurable_snd
  have ht : ∀ᵐ x ∂ν.prod (iid p),
      H ((v (walk R x),letter x), g (walk R x).2) = g x.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hq] with x hx
    exact hx.symm
  rw [D.residual hR hs hm hb base hL hg hq hr he n,
    ← D.recover hR hs hg' hH ht, nsmul_eq_mul, mul_eq_zero]
  simp [hn]

end FlagRecovery.Decoder
end
