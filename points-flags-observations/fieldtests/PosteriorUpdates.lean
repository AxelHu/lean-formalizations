import RelativeDecoding
import OneStepDecoding

/-! ### DecoderPullCost -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Extend a state by a copy of the input from which it was obtained, and sample a test
using only that state. The law of the extended sample given the state and test is unchanged. -/
theorem extend_by_input [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → Y} (hf : Measurable f)
    (κ : Kernel Y Z) [IsMarkovKernel κ] :
    (μ ⊗ₘ κ.comap f hf).map (fun p ↦ ((f p.1, p.2), p.1)) =
      (μ.map f ⊗ₘ κ) ⊗ₘ (posterior μ f id).comap Prod.fst measurable_fst := by
  let r := fun x ↦ (f x, x)
  have hr : Measurable r := by unfold r; fun_prop
  have he := change_record μ (κ.comap (Prod.fst : Y × X → Y) measurable_fst) hr
  have hd : μ.map r = μ.map f ⊗ₘ posterior μ f id := by
    have h := Measure.disintegrate (μ.map r) (μ.map r).condKernel
    have hπ : (μ.map r).fst = μ.map f := Measure.fst_map_prodMk measurable_id
    rw [hπ] at h
    exact h.symm
  rw [hd] at he
  rw [← exchange, ← he, Measure.map_map measurable_flipLast (by fun_prop)]
  rfl

/-- Relative entropy of a change of prediction kernels depends on the law of the
parameter, not on the space on which this parameter was realized. -/
theorem pull_cost [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace Y] [StandardBorelSpace Z]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → Y} (hf : Measurable f)
    (κ η : Kernel Y Z) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ.comap f hf) (μ ⊗ₘ η.comap f hf) =
      klDiv (μ.map f ⊗ₘ κ) (μ.map f ⊗ₘ η) := by
  have he : MeasurableEmbedding (fun p : X × Z ↦ ((f p.1, p.2), p.1)) := by
    apply Measurable.measurableEmbedding (by fun_prop)
    intro u v h
    exact Prod.ext (congrArg Prod.snd h) (congrArg (fun q ↦ q.1.2) h)
  rw [← embed_kl he, extend_by_input, extend_by_input, klDiv_compProd_left]

end FlagRecovery.Decoder
end

/-! ### DecoderRecord -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω} {a : Ω → A} {v : Ω → Y}

/-- An observation which can be moved both ways with a known letter. -/
structure Record (μ : Measure Ω) (v : Ω → Y) (T : Ω → Ω) (a : Ω → A) where
  observable : Measurable v
  shift : Measurable T
  letter : Measurable a
  fresh : Fresh μ v T a
  push : Y × A → Y
  map_push : Measurable push
  forward : ∀ᵐ x ∂μ, v x = push (v (T x), a x)
  pull : Y × A → Y
  map_pull : Measurable pull
  backward : ∀ᵐ x ∂μ, v (T x) = pull (v x, a x)

namespace Record

theorem stationary (D : Record μ v T a) : μ.map T = μ := by
  obtain ⟨Q, hQ, hv, he⟩ := D.fresh
  rw [← Measure.fst_map_prodMk D.letter, he, Measure.fst_compProd]

theorem reset (D : Record μ v T a) :
    (μ.map (fun x ↦ (v x, a x))).map D.pull = μ.map v := by
  have hm : (μ.map fun x ↦ D.pull (v x, a x)) = μ.map (v ∘ T) :=
    Measure.map_congr (D.backward.mono fun _ h ↦ h.symm)
  rw [Measure.map_map D.map_pull (D.observable.prodMk D.letter)]
  exact hm.trans (by rw [← Measure.map_map D.observable D.shift, D.stationary])

/-- Reverse one letter. A test of the first record and letter can be replaced by
a function of the shifted record, uniformly for all tests of the shifted sample. -/
theorem transfer (D : Record μ v T a) {H : Y × A → ℝ≥0∞} (hH : Measurable H) :
    ∃ F : Y → ℝ≥0∞, Measurable F ∧ ∀ f : Ω → ℝ≥0∞, Measurable f →
      (∫⁻ x, H (v x, a x) * f (T x) ∂μ) = ∫⁻ x, F (v x) * f x ∂μ := by
  obtain ⟨Q, hQ, hv, he⟩ := D.fresh
  let B := fun p : Y × A ↦ H (D.push p, p.2)
  have hB : Measurable B := hH.comp (D.map_push.prodMk measurable_snd)
  refine ⟨average Q B, measurable_average hB, ?_⟩
  intro f hf
  let G := fun p : Ω × A ↦ B (v p.1, p.2) * f p.1
  have hG : Measurable G := by unfold G; fun_prop
  trans ∫⁻ x, G (T x, a x) ∂μ
  · apply lintegral_congr_ae
    filter_upwards [D.forward] with x hx
    simp only [G, B, ← hx]
  rw [← lintegral_map hG (D.shift.prodMk D.letter), he, Measure.lintegral_compProd hG]
  exact lintegral_congr fun x ↦ lintegral_mul_const (μ := Q (v x)) (f x)
    (hB.comp (measurable_prodMk_left (x := v x)))

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] {w : Ω → X}

theorem next_test (D : Record μ v T a) (hw : Measurable w)
    {H : Y × A → ℝ≥0∞} (hH : Measurable H) {k : X → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ x, H (v x, a x) * k (w (T x)) ∂μ) =
      ∫⁻ x, H (v x, a x) * (∫⁻ t, k t ∂posterior μ v w (D.pull (v x, a x))) ∂μ := by
  obtain ⟨F, hF, e⟩ := D.transfer hH
  let r := fun y ↦ ∫⁻ t, k t ∂posterior μ v w y
  have hr : Measurable r := hk.lintegral_kernel
  rw [e (fun x ↦ k (w x)) (hk.comp hw)]
  have eq := posterior_integral (μ := μ) D.observable hw (hk.comp measurable_snd) hF
  have eq' : (∫⁻ x, F (v x) * k (w x) ∂μ) = ∫⁻ x, F (v x) * r (v x) ∂μ :=
    (lintegral_congr fun _ ↦ mul_comm _ _).trans
      (eq.trans (lintegral_congr fun _ ↦ mul_comm _ _))
  rw [eq', ← e (fun x ↦ r (v x)) (hr.comp D.observable)]
  apply lintegral_congr_ae
  filter_upwards [D.backward] with x hx
  rw [hx]

end Record

end FlagRecovery.Decoder
end

/-! ### DecoderPredictor -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y A X : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω} {a : Ω → A} {v : Ω → Y}
    {w : Ω → X}

theorem joint_posterior (hw : Measurable w) :
    (μ.map fun x ↦ (v x, w x)) = μ.map v ⊗ₘ posterior μ v w := by
  have he := Measure.disintegrate (μ.map fun x ↦ (v x, w x))
    (μ.map fun x ↦ (v x, w x)).condKernel
  rw [Measure.fst_map_prodMk hw] at he
  exact he.symm

namespace Record

/-- The conditional law of a test on the shifted sample, with both the first
letter and the current record known. -/
theorem next_law (D : Record μ v T a) (hw : Measurable w) :
    (μ.map fun x ↦ ((v x, a x), w (T x))) =
    (μ.map fun x ↦ (v x, a x)) ⊗ₘ (posterior μ v w).comap D.pull D.map_pull := by
  apply Measure.ext_prod
  intro S B hS hB
  let H := S.indicator (1 : Y × A → ℝ≥0∞)
  let k := B.indicator (1 : X → ℝ≥0∞)
  have hH : Measurable H := measurable_one.indicator hS
  have hk : Measurable k := measurable_one.indicator hB
  let L := (posterior μ v w).comap D.pull D.map_pull
  have hm : Measurable fun y ↦ L y B := L.measurable_coe hB
  have hr : Measurable fun x ↦ ((v x, a x), w (T x)) :=
    (D.observable.prodMk D.letter).prodMk (hw.comp D.shift)
  rw [Measure.map_apply hr (hS.prod hB), ← lintegral_indicator_one (hr (hS.prod hB)),
    Measure.compProd_apply_prod hS hB, ← lintegral_indicator hS,
    lintegral_map (hm.indicator hS) (D.observable.prodMk D.letter)]
  refine Eq.trans ?_ ((D.next_test hw hH hk).trans ?_)
  · refine lintegral_congr fun x ↦ ?_
    have mem : x ∈ (fun t ↦ ((v t, a t), w (T t))) ⁻¹' (S ×ˢ B) ↔
        (v x, a x) ∈ S ∧ w (T x) ∈ B := Iff.rfl
    by_cases hs : (v x, a x) ∈ S
    · by_cases hb : w (T x) ∈ B
      · rw [indicator_of_mem (mem.mpr ⟨hs, hb⟩)]
        simp [H, k, hs, hb]
      · rw [indicator_of_notMem (mt (fun hx ↦ (mem.mp hx).2) hb)]
        simp [k, hb]
    · rw [indicator_of_notMem (mt (fun hx ↦ (mem.mp hx).1) hs)]
      simp [H, hs]
  · refine lintegral_congr fun x ↦ ?_
    unfold k
    rw [lintegral_indicator_one hB]
    by_cases hs : (v x, a x) ∈ S <;> simp [H, Set.indicator, hs, L, Kernel.comap_apply]

variable [StandardBorelSpace A] [Nonempty A]

/-- The full predictor at the current record is built by sampling the first
letter, pulling back the record, and using the original predictor there. -/
theorem pair_posterior (D : Record μ v T a) (hw : Measurable w) :
    posterior μ v (fun x ↦ (a x, w (T x))) =ᵐ[μ.map v]
      posterior μ v a ⊗ₖ (posterior μ v w).comap D.pull D.map_pull := by
  let L := posterior μ v a ⊗ₖ (posterior μ v w).comap D.pull D.map_pull
  let π := μ.map fun x ↦ (v x, (a x, w (T x)))
  have he : π = μ.map v ⊗ₘ L := by
    apply MeasurableEquiv.prodAssoc.symm.map_measurableEquiv_injective
    unfold L π
    rw [Measure.compProd_assoc, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (show Measurable (fun x ↦ (v x, a x, w (T x))) from
        D.observable.prodMk (D.letter.prodMk (hw.comp D.shift))),
      ← joint_posterior D.letter]
    exact D.next_law hw
  change π.condKernel =ᵐ[μ.map v] L
  simp only [he]
  exact condKernel_compProd _ _

end Record

end FlagRecovery.Decoder
end

/-! ### DecoderPrior -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y B A X : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace A] [MeasurableSpace X]

theorem kernel_pull_pair (κ : Kernel B A) [IsMarkovKernel κ]
    (η : Kernel (B × A) X) [IsMarkovKernel η] {b : Y → B} (hb : Measurable b) :
    (κ ⊗ₖ η).comap b hb = κ.comap b hb ⊗ₖ η.comap
      (fun q : Y × A ↦ (b q.1, q.2)) (by fun_prop) := by
  ext y s hs
  rw [Kernel.comap_apply, Kernel.compProd_apply hs, Kernel.compProd_apply hs]
  rfl

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω} {a : Ω → A}
    {v : Ω → Y} {w : Ω → X} {b : Y → B}

/-- Conditional law of a test when only the base of the current observation is given. -/
def prior (μ : Measure Ω) [IsFiniteMeasure μ] (v : Ω → Y) (w : Ω → X)
    {b : Y → B} (hb : Measurable b) : Kernel Y X :=
  (posterior μ (b ∘ v) w).comap b hb

instance {hb : Measurable b} : IsMarkovKernel (prior μ v w hb) := by
  unfold prior
  infer_instance

def nextPrior (E : Record μ (b ∘ v) T a) (hb : Measurable b) (w : Ω → X) :
    Kernel (Y × A) X := (posterior μ (b ∘ v) w).comap
      (fun q ↦ E.pull (b q.1, q.2))
      (E.map_pull.comp ((hb.comp measurable_fst).prodMk measurable_snd))

instance {E : Record μ (b ∘ v) T a} {hb : Measurable b} :
    IsMarkovKernel (nextPrior E hb w) := by
  unfold nextPrior
  infer_instance

theorem prior_law (E : Record μ (b ∘ v) T a) (hb : Measurable b)
    (hv : Measurable v) (hw : Measurable w) :
    (μ.map v ⊗ₘ prior μ v (fun x ↦ (a x, w (T x))) hb).map MeasurableEquiv.prodAssoc.symm =
      (μ.map v ⊗ₘ prior μ v a hb) ⊗ₘ nextPrior E hb w := by
  have ha := E.pair_posterior hw
  rw [← Measure.map_map hb hv] at ha
  have hm := ae_of_ae_map hb.aemeasurable ha
  let L := (posterior μ (b ∘ v) w).comap E.pull E.map_pull
  have eq : (μ.map v ⊗ₘ prior μ v (fun x ↦ (a x, w (T x))) hb) =
      μ.map v ⊗ₘ (posterior μ (b ∘ v) a ⊗ₖ L).comap b hb :=
    Measure.compProd_congr hm
  rw [eq, kernel_pull_pair, Measure.compProd_assoc]
  rfl

theorem measurable_relation [StandardBorelSpace B] {C : Type*} [MeasurableSpace C]
    {f h : C → B} (hf : Measurable f) (hh : Measurable h) :
    MeasurableSet {q | f q = h q} := by
  have em := measurableEmbedding_embeddingReal B
  have hs := measurableSet_eq_fun (em.measurable.comp hf) (em.measurable.comp hh)
  simpa only [Function.comp_apply, em.injective.eq_iff] using hs

omit [StandardBorelSpace A] [Nonempty A] in
/-- The true law of the first observed pair may be singular to the reference law.
Compatibility of the updates is only needed on the true law. -/
theorem nextPrior_law [StandardBorelSpace B] (D : Record μ v T a) (E : Record μ (b ∘ v) T a)
    (hb : Measurable b) :
    (μ.map fun x ↦ (v x, a x)) ⊗ₘ nextPrior E hb w =
    (μ.map fun x ↦ (v x, a x)) ⊗ₘ (prior μ v w hb).comap D.pull D.map_pull := by
  apply Measure.compProd_congr
  have hp : ∀ᵐ q ∂μ.map (fun x ↦ (v x, a x)), E.pull (b q.1, q.2) = b (D.pull q) := by
    have hm := D.observable.prodMk D.letter
    have hs : MeasurableSet {q : Y × A | E.pull (b q.1, q.2) = b (D.pull q)} := by
      exact measurable_relation
        (show Measurable (fun q : Y × A ↦ E.pull (b q.1, q.2)) from
          E.map_pull.comp ((hb.comp measurable_fst).prodMk measurable_snd))
        (show Measurable (fun q ↦ b (D.pull q)) from hb.comp D.map_pull)
    rw [ae_map_iff hm.aemeasurable hs]
    filter_upwards [D.backward, E.backward] with x hx he
    exact he.symm.trans (congrArg b hx)
  filter_upwards [hp] with q hq
  simp only [prior, nextPrior, Kernel.comap_apply, hq]

end FlagRecovery.Decoder
end

/-! ### DecoderPair -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y B A X : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace A] [MeasurableSpace X]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace B] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω} {a : Ω → A}
    {v : Ω → Y} {w : Ω → X} {b : Y → B}

/-- The new letter adds exactly its one-step conditional information to any
future test made in the shifted sample. Equality is in the extended nonnegative reals. -/
theorem relative_pair (D : Record μ v T a) (E : Record μ (b ∘ v) T a)
    (hb : Measurable b) (hw : Measurable w) :
    relative μ v (fun x ↦ (a x, w (T x))) hb = relative μ v a hb + relative μ v w hb := by
  let l := μ.map fun x ↦ (v x, a x)
  have he := (MeasurableEquiv.prodAssoc (α := Y) (β := A) (γ := X)).symm.measurableEmbedding
  have hd : (μ.map fun x ↦ (v x, a x, w (T x))).map MeasurableEquiv.prodAssoc.symm =
      l ⊗ₘ (posterior μ v w).comap D.pull D.map_pull := by
    rw [Measure.map_map he.measurable (show Measurable (fun x ↦ (v x, a x, w (T x))) from
      D.observable.prodMk (D.letter.prodMk (hw.comp D.shift)))]
    exact D.next_law hw
  change klDiv (μ.map fun x ↦ (v x, a x, w (T x)))
    (μ.map v ⊗ₘ prior μ v (fun x ↦ (a x, w (T x))) hb) =
    klDiv l (μ.map v ⊗ₘ prior μ v a hb) + klDiv (μ.map fun x ↦ (v x, w x))
      (μ.map v ⊗ₘ prior μ v w hb)
  rw [← embed_kl he, hd, prior_law E hb D.observable hw, klDiv_compProd_eq_add]
  apply congrArg (_ + ·)
  unfold l
  rw [nextPrior_law D E hb, pull_cost _ D.map_pull, D.reset, ← joint_posterior hw]

end FlagRecovery.Decoder
end
