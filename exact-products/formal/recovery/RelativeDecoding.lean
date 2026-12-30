import OneStepDecoding
import IndependentLetters

/-! ### DecoderSeed -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {S A X : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace X]

def letter (x : S × (ℕ → A)) : A := x.2 0

def walk (R : S × A → S) (x : S × (ℕ → A)) : S × (ℕ → A) :=
  (R (x.1, letter x), fun n ↦ x.2 (n + 1))

@[fun_prop] lemma measurable_letter : Measurable (letter (S := S) (A := A)) :=
  (measurable_pi_apply 0).comp measurable_snd

@[fun_prop] lemma measurable_walk {R : S × A → S} (hR : Measurable R) :
    Measurable (walk R) :=
  (hR.comp (measurable_fst.prodMk measurable_letter)).prodMk
    (measurable_pi_lambda _ fun n ↦ (measurable_pi_apply (n+1)).comp measurable_snd)

omit [MeasurableSpace S] [MeasurableSpace A] in
theorem tape_walk (R : S × A → S) (x : S × (ℕ → A)) :
    tape (walk R) letter x = x.2 := by
  funext n
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change letter ((walk R)^[n + 1] x) = _
    rw [Function.iterate_succ_apply]
    exact ih (walk R x)

variable (ν : Measure S) [IsProbabilityMeasure ν] (p : Measure A) [IsProbabilityMeasure p]
    {R : S × A → S}

theorem seed_law (hR : Measurable R) :
    ((ν.prod (iid p)).map fun x ↦ (walk R x, letter x)) =
      separate (iid p) ((ν.prod p).map fun q ↦ (R q, q.2)) := by
  let L := fun y : A × (ℕ → A) ↦ prepend y.1 y.2
  have hL : Measurable L := measurable_prepend
  have hleft := Measure.map_prod_map ν (p.prod (iid p))
    measurable_id hL
  have hp : (p.prod (iid p)).map L = iid p := iid_prepend p
  rw [Measure.map_id, hp] at hleft
  have hright := Measure.map_prod_map (ν.prod p) (iid p)
    (hR.prodMk measurable_snd) measurable_id
  rw [Measure.map_id] at hright
  have hm : Measurable (fun x ↦ (walk R x, letter x)) :=
    (measurable_walk hR).prodMk measurable_letter
  rw [hleft, ← Measure.prodAssoc_prod, Measure.map_map hm (measurable_id.prodMap hL),
      Measure.map_map (hm.comp (measurable_id.prodMap hL)) MeasurableEquiv.prodAssoc.measurable]
  conv_rhs =>
    rw [separate, ← Measure.prod_swap, hright, Measure.map_map measurable_swap
    ((hR.prodMk measurable_snd).prodMap measurable_id), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- No independence between the updated seed and the consumed letter is assumed.
Disintegrate their actual joint law at the updated seed. -/
theorem fresh_seed [StandardBorelSpace A] [Nonempty A]
    (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    {U : S × (ℕ → A) → X} (hU : Measurable U)
    {read : X → S} (hr : Measurable read)
    (he : ∀ᵐ x ∂ν.prod (iid p), read (U x) = x.1) :
    Fresh (ν.prod (iid p)) U (walk R) letter := by
  let π := (ν.prod p).map fun q ↦ (R q, q.2)
  have hd : π = ν ⊗ₘ π.condKernel := by
    have hπ : π.fst = ν := (Measure.fst_map_prodMk measurable_snd).trans hs
    have ht := Measure.disintegrate π π.condKernel
    rw [hπ] at ht
    exact ht.symm
  have eq := separate_kernel (iid p) ν π.condKernel
  rw [← hd] at eq
  refine ⟨π.condKernel.comap read hr, inferInstance, hU, ?_⟩
  rw [seed_law ν p hR]
  apply eq.trans
  apply Measure.compProd_congr
  filter_upwards [he] with x h
  simp only [Kernel.comap_apply, h]

end FlagRecovery.Decoder
end

/-! ### DecoderConditional -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Y} {g : Ω → Z} {w : Ω → X}

/-- The two records drawn independently over a common base can be drawn in either
order. This is important for conditioning on an infinite stream of marks. -/
theorem exchange (ν : Measure Y) [IsFiniteMeasure ν]
    (κ : Kernel Y Z) [IsMarkovKernel κ] (η : Kernel Y X) [IsMarkovKernel η] :
    ((ν ⊗ₘ κ) ⊗ₘ η.comap Prod.fst measurable_fst).map flipLast =
      (ν ⊗ₘ η) ⊗ₘ κ.comap Prod.fst measurable_fst := by
  ext s hs
  let f := s.indicator (1 : (Y × X) × Z → ℝ≥0∞)
  have hf : Measurable f := measurable_one.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_map hf measurable_flipLast]
  let u := fun p : (Y × Z) × X ↦ f (flipLast p)
  have hu : Measurable u := hf.comp measurable_flipLast
  rw [Measure.lintegral_compProd hu, Measure.lintegral_compProd
      (Measurable.lintegral_kernel_prod_right' hu),
    Measure.lintegral_compProd hf, Measure.lintegral_compProd
      (Measurable.lintegral_kernel_prod_right' hf)]
  refine lintegral_congr fun y ↦ ?_
  have hm : Measurable (Function.uncurry (fun z x ↦ f ((y, x), z))) := by
    unfold Function.uncurry
    fun_prop
  exact lintegral_lintegral_swap (μ := κ y) (ν := η y)
    (f := fun z x ↦ f ((y, x), z)) hm.aemeasurable

/-- Compare with a reference input law chosen from the visible record. If the
reference is the law given only the marks, this is conditional mutual information. -/
def given (μ : Measure Ω) (v : Ω → Y) (w : Ω → X) (η : Kernel Y X) : ℝ≥0∞ :=
  klDiv (μ.map fun x ↦ (v x, w x)) (μ.map v ⊗ₘ η)

def refinedGiven (μ : Measure Ω) (v : Ω → Y) (g : Ω → Z) (w : Ω → X)
    (η : Kernel Y X) : ℝ≥0∞ :=
  klDiv (μ.map fun x ↦ ((v x, w x), g x))
    (((μ.map fun x ↦ (v x, g x)) ⊗ₘ η.comap Prod.fst measurable_fst).map flipLast)

variable [StandardBorelSpace Z] [Nonempty Z]

theorem given_gap (hg : Measurable g) (η : Kernel Y X) [IsMarkovKernel η] :
    refinedGiven μ v g w η = given μ v w η +
      klDiv (μ.map fun x ↦ ((v x, w x), g x))
        ((μ.map fun x ↦ (v x, w x)) ⊗ₘ (posterior μ v g).comap Prod.fst measurable_fst) := by
  have hd : (μ.map fun x ↦ (v x, g x)) = μ.map v ⊗ₘ posterior μ v g := by
    have he := Measure.disintegrate (μ.map fun x ↦ (v x, g x))
      (μ.map fun x ↦ (v x, g x)).condKernel
    rw [Measure.fst_map_prodMk hg] at he
    exact he.symm
  unfold refinedGiven given
  rw [hd, exchange, observation_gap, Measure.fst_map_prodMk hg]

theorem given_equality (hg : Measurable g) {η : Kernel Y X} [IsMarkovKernel η]
    (hfin : given μ v w η ≠ ∞) :
    refinedGiven μ v g w η = given μ v w η ↔ Sufficient μ v g w := by
  rw [given_gap hg]
  have add (b : ℝ≥0∞) : given μ v w η + b = given μ v w η ↔ b = 0 := by
    simpa only [add_zero] using ENNReal.add_right_inj (b := b) (c := 0) hfin
  rw [add, klDiv_eq_zero_iff]
  rfl

end FlagRecovery.Decoder
end

/-! ### DecoderCoordinates -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]

/-- KL is invariant under a reversible change of coordinates, even when singular. -/
theorem embed_kl {f : X → Y} (hf : MeasurableEmbedding f) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  by_cases h : μ ≪ ν
  · rw [klDiv_eq_lintegral_klFun_of_ac (h.map hf.measurable), klDiv_eq_lintegral_klFun_of_ac h,
      lintegral_map (by fun_prop) hf.measurable]
    apply lintegral_congr_ae
    filter_upwards [hf.rnDeriv_map μ ν] with x hx
    change ((μ.map f).rnDeriv (ν.map f)) (f x) = μ.rnDeriv ν x at hx
    simp only [hx]
  have h' : ¬ μ.map f ≪ ν.map f := by
    intro he
    apply h
    intro S hS
    specialize he (s := f '' S)
    simpa only [hf.map_apply, Set.preimage_image_eq _ hf.injective] using
      he (by simpa only [hf.map_apply, Set.preimage_image_eq _ hf.injective] using hS)
  rw [klDiv_of_not_ac h', klDiv_of_not_ac h]

variable [StandardBorelSpace X] [StandardBorelSpace Z] [StandardBorelSpace Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Y} {g : Ω → Z} {w : Ω → X}

/-- The conditional information of a genuine refinement. Keeping a second copy of
the visible record in the joint law is immaterial. -/
theorem refine_factor (hg : Measurable g) (hw : Measurable w)
    {p : Z → Y} (hp : Measurable p) (he : ∀ᵐ x ∂μ, p (g x) = v x)
    (η : Kernel Y X) [IsMarkovKernel η] :
    given μ g w (η.comap p hp) = refinedGiven μ v g w η := by
  let f := fun q : Z × X ↦ ((p q.1, q.2), q.1)
  have hf : MeasurableEmbedding f := by
    apply Measurable.measurableEmbedding (by unfold f; fun_prop)
    intro a b h
    exact Prod.ext (congrArg Prod.snd h) (congrArg (fun r ↦ r.1.2) h)
  have hl : (μ.map fun x ↦ (g x, w x)).map f =
      μ.map fun x ↦ ((v x, w x), g x) := by
    rw [Measure.map_map hf.measurable (hg.prodMk hw)]
    apply Measure.map_congr
    filter_upwards [he] with x hx
    exact Prod.ext (Prod.ext hx rfl) rfl
  let r := fun z ↦ (p z, z)
  have hr : Measurable r := by unfold r; fun_prop
  have hπ : (μ.map g).map r = μ.map fun x ↦ (v x, g x) := by
    rw [Measure.map_map hr hg]
    apply Measure.map_congr
    filter_upwards [he] with x hx
    exact Prod.ext hx rfl
  have hc := change_record (μ.map g) (η.comap (Prod.fst : Y × Z → Y) measurable_fst) hr
  rw [hπ] at hc
  have ht : (μ.map g ⊗ₘ η.comap p hp).map f =
      ((μ.map fun x ↦ (v x, g x)) ⊗ₘ η.comap Prod.fst measurable_fst).map flipLast := by
    rw [← hc, Measure.map_map measurable_flipLast (by fun_prop)]
    rfl
  unfold given refinedGiven
  rw [← embed_kl hf, hl, ht]

end FlagRecovery.Decoder
end

/-! ### DecoderRelative -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y A Z B : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace Z] [MeasurableSpace B]
    [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {v : Ω → Y} {g : Ω → Z} {a : Ω → A} {T : Ω → Ω}

theorem sufficient_of_reading (hv : Measurable v) (ha : Measurable a) (hg : Measurable g)
    {d : Y → Z} (hd : Measurable d) (he : ∀ᵐ u ∂μ, d (v u) = g u) :
    Sufficient μ v g a := by
  have h := recovered_graph hg hv hd he
  let κ := posterior μ v g
  have hm := change_record μ (κ.comap (Prod.fst : Y × A → Y) measurable_fst) (hv.prodMk ha)
  have hκ : (κ.comap (Prod.fst : Y × A → Y) measurable_fst).comap _
      (hv.prodMk ha) = κ.comap v hv := rfl
  rw [hκ] at hm
  change (μ.map fun u ↦ (u, g u)) = μ ⊗ₘ κ.comap v hv at h
  rw [← h, Measure.map_map (by fun_prop)
    (show Measurable (fun u ↦ (u, g u)) by fun_prop)] at hm
  exact hm

variable [StandardBorelSpace A] [Nonempty A]

/-- The base is already read by the visible observation. The reference law samples
the actual first letter conditionally on that base, independently of the observation. -/
def relative (μ : Measure Ω) [IsFiniteMeasure μ] (v : Ω → Y)
    (a : Ω → A) {b : Y → B} (hb : Measurable b) : ℝ≥0∞ :=
  given μ v a ((posterior μ (b ∘ v) a).comap b hb)

variable [StandardBorelSpace Y]

omit [Nonempty Z] in
theorem relative_refinement (hg : Measurable g) (ha : Measurable a)
    {r : Z → Y} (hr : Measurable r) (he : ∀ᵐ x ∂μ, r (g x) = v x)
    {b : Y → B} (hb : Measurable b) :
    relative μ g a (hb.comp hr) = refinedGiven μ v g a
      ((posterior μ (b ∘ v) a).comap b hb) := by
  have heq : posterior μ ((b ∘ r) ∘ g) a = posterior μ (b ∘ v) a := by
    have hm : (μ.map fun x ↦ (((b ∘ r) ∘ g) x, a x)) =
        μ.map fun x ↦ ((b ∘ v) x, a x) := by
      apply Measure.map_congr
      filter_upwards [he] with x h
      exact Prod.ext (congrArg b h) rfl
    unfold posterior
    simp only [hm]
  unfold relative
  rw [heq]
  exact refine_factor hg ha hr he ((posterior μ (b ∘ v) a).comap b hb)

/-- An equality of genuine conditional informations at just one letter. The
information about the base itself may be infinite. -/
theorem Step.relative_iff (σ : Step μ v g T a)
    {r : Z → Y} (hr : Measurable r) (he : ∀ᵐ x ∂μ, r (g x) = v x)
    {b : Y → B} (hb : Measurable b) (hfin : relative μ v a hb ≠ ∞)
    (hc : ∃ G : Y × (ℕ → A) → Z, Measurable G ∧ ∀ᵐ x ∂μ, G (v x, tape T a x) = g x) :
    (∃ d : Y → Z, Measurable d ∧ ∀ᵐ x ∂μ, d (v x) = g x) ↔
      relative μ g a (hb.comp hr) = relative μ v a hb := by
  rw [relative_refinement σ.hg σ.ha hr he hb]
  unfold relative at hfin ⊢
  rw [given_equality σ.hg hfin]
  constructor
  · rintro ⟨d, hd, h⟩
    exact sufficient_of_reading σ.hv σ.ha σ.hg hd h
  · intro h
    exact decode_prediction σ.hv (measurable_tape σ.hT σ.ha) _
      (σ.independence h) hc

end FlagRecovery.Decoder
end

/-! ### DecoderBoundary -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {S A Y Z B : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace B]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [StandardBorelSpace Z] [Nonempty Z]
    {ν : Measure S} [IsProbabilityMeasure ν] {p : Measure A} [IsProbabilityMeasure p]
    {R : S × A → S} {v : S × (ℕ → A) → Y} {g : S × (ℕ → A) → Z}

/-- Data on an independent inverse seed and one-sided iid walk. The identities in
charts need only hold almost surely. The visible record includes the seed. -/
structure Boundary (ν : Measure S) (p : Measure A) [IsProbabilityMeasure p]
    (R : S × A → S) (v : S × (ℕ → A) → Y) (g : S × (ℕ → A) → Z) where
  inverse_measurable : Measurable R
  stationary : (ν.prod p).map R = ν
  visible : Measurable v
  fine : Measurable g
  read : Y → S
  read_measurable : Measurable read
  seed : ∀ᵐ x ∂ν.prod (iid p), read (v x) = x.1
  project : Z → Y
  project_measurable : Measurable project
  nested : ∀ᵐ x ∂ν.prod (iid p), project (g x) = v x
  action : Z × A → Z
  action_measurable : Measurable action
  forward : ∀ᵐ x ∂ν.prod (iid p), g x = action (g (walk R x), letter x)
  pull : Y × A → Y
  pull_measurable : Measurable pull
  backward : ∀ᵐ x ∂ν.prod (iid p), v (walk R x) = pull (v x, letter x)

def Boundary.step (D : Boundary ν p R v g) :
    Step (ν.prod (iid p)) v g (walk R) letter where
  hv := D.visible
  hg := D.fine
  ha := measurable_letter
  hT := measurable_walk D.inverse_measurable
  fresh := fresh_seed ν p D.inverse_measurable D.stationary (D.visible.prodMk D.fine)
    (D.read_measurable.comp measurable_fst) D.seed
  push := fun q ↦ (D.project (D.action (q.1.2, q.2)), D.action (q.1.2, q.2))
  push_measurable := by
    have hm := D.action_measurable
    have ht := D.project_measurable
    fun_prop
  forward := by
    filter_upwards [D.nested, D.forward] with x hx hx'
    exact Prod.ext (hx.symm.trans (congrArg D.project hx')) hx'
  pull := D.pull
  pull_measurable := D.pull_measurable
  backward := D.backward

/-- A conditional one-letter criterion for measurable recovery. No premise on
information about the marks, finite-word entropies or conditional dimensions. -/
theorem Boundary.one_letter (D : Boundary ν p R v g)
    {b : Y → B} (hb : Measurable b)
    (hfin : relative (ν.prod (iid p)) v letter hb ≠ ∞) :
    (∃ d : Y → Z, Measurable d ∧ ∀ᵐ x ∂ν.prod (iid p), d (v x) = g x) ↔
      relative (ν.prod (iid p)) g letter (hb.comp D.project_measurable) =
        relative (ν.prod (iid p)) v letter hb := by
  refine D.step.relative_iff D.project_measurable D.nested hb hfin ?_
  refine ⟨fun q ↦ g (D.read q.1, q.2),
    D.fine.comp ((D.read_measurable.comp measurable_fst).prodMk measurable_snd), ?_⟩
  filter_upwards [D.seed] with x hx
  simp only [hx, tape_walk, Prod.mk.eta]

end FlagRecovery.Decoder
end

/-! ### DecoderDirac -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {v : Ω → Y} {g : Ω → Z}

/-- A decoder for the two actual random variables is equivalent to the actual
conditional kernel being the corresponding Dirac kernel. -/
theorem posterior_reading (hv : Measurable v) (hg : Measurable g)
    {d : Y → Z} (hd : Measurable d) :
    (∀ᵐ u ∂μ, d (v u) = g u) ↔
      ∀ᵐ y ∂μ.map v, posterior μ v g y = Measure.dirac (d y) := by
  let π := μ.map fun x ↦ (v x, g x)
  let η := Kernel.deterministic d hd
  have hd' : Measurable (fun y ↦ (y, d y)) := by fun_prop
  change _ ↔ π.condKernel =ᵐ[μ.map v] η
  constructor
  · intro he
    have heq : π = (μ.map v) ⊗ₘ η := by
      rw [show η = Kernel.deterministic d hd from rfl, Measure.compProd_deterministic hd,
        Measure.map_map hd' hv]
      apply Measure.map_congr
      filter_upwards [he] with x hx
      exact Prod.ext rfl hx.symm
    simp only [heq]
    exact condKernel_compProd _ _
  · intro hκ
    have heq : π = (μ.map v).map (fun y ↦ (y, d y)) := by
      have e := Measure.disintegrate π π.condKernel
      have hπ : π.fst = μ.map v := Measure.fst_map_prodMk hg
      rw [hπ, Measure.compProd_congr hκ] at e
      exact e.symm.trans (Measure.compProd_deterministic hd)
    have he : ∀ᵐ p ∂π, d p.1 = p.2 := by
      have em := measurableEmbedding_embeddingReal Z
      have hs : MeasurableSet {p : Y × Z | d p.1 = p.2} := by
        have h := measurableSet_eq_fun (em.measurable.comp (hd.comp measurable_fst))
          (em.measurable.comp (measurable_snd (α := Y)))
        simpa only [Function.comp_apply, em.injective.eq_iff] using h
      rw [heq, ae_map_iff hd'.aemeasurable hs]
      exact ae_of_all _ fun _ ↦ rfl
    exact ae_of_ae_map (hv.prodMk hg).aemeasurable he

theorem dirac_iff (hv : Measurable v) (hg : Measurable g) :
    (∀ᵐ y ∂μ.map v, ∃ z, posterior μ v g y = Measure.dirac z) ↔
    ∃ d : Y → Z, Measurable d ∧ ∀ᵐ u ∂μ, d (v u) = g u := by
  constructor
  · intro h
    obtain ⟨d, hd, he⟩ := read_dirac (posterior μ v g)
    refine ⟨d, hd, (posterior_reading hv hg hd).mpr ?_⟩
    filter_upwards [h] with y hy
    obtain ⟨z, hz⟩ := hy
    rw [he y z hz, hz]
  · rintro ⟨d, hd, h⟩
    filter_upwards [(posterior_reading hv hg hd).mp h] with y hy
    exact ⟨_, hy⟩

end FlagRecovery.Decoder
end

/-! ### DecoderIntrinsic -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {S A Y Z B : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace B]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [StandardBorelSpace Z] [Nonempty Z]
    {ν : Measure S} [IsProbabilityMeasure ν] {p : Measure A} [IsProbabilityMeasure p]
    {R : S × A → S} {v : S × (ℕ → A) → Y} {g : S × (ℕ → A) → Z}

theorem Boundary.point_mass (D : Boundary ν p R v g)
    {b : Y → B} (hb : Measurable b) (hfin : relative (ν.prod (iid p)) v letter hb ≠ ∞) :
    (∀ᵐ y ∂(ν.prod (iid p)).map v,
      ∃ z, posterior (ν.prod (iid p)) v g y = Measure.dirac z) ↔
    relative (ν.prod (iid p)) g letter (hb.comp D.project_measurable) =
      relative (ν.prod (iid p)) v letter hb :=
  (dirac_iff D.visible D.fine).trans (D.one_letter hb hfin)

/-- Remove the independent reference flag when the records admit intrinsic versions.
Additional marks can be included in V. No continuity of the decoder is asserted. -/
theorem Boundary.intrinsic {U W : Type*} [MeasurableSpace U] [MeasurableSpace W]
    (D : Boundary ν p R v g)
    {b : Y → B} (hb : Measurable b) (hfin : relative (ν.prod (iid p)) v letter hb ≠ ∞)
    (he : relative (ν.prod (iid p)) g letter (hb.comp D.project_measurable) =
      relative (ν.prod (iid p)) v letter hb)
    {V : (ℕ → A) → U} {G : (ℕ → A) → W}
    {chart : S × U → Y} (hchart : Measurable chart)
    (hc : ∀ᵐ x ∂ν.prod (iid p), chart (x.1, V x.2) = v x)
    {forget : Z → W} (hforget : Measurable forget)
    (hf : ∀ᵐ x ∂ν.prod (iid p), forget (g x) = G x.2) :
    ∃ d : U → W, Measurable d ∧ ∀ᵐ w ∂iid p, d (V w) = G w := by
  obtain ⟨d, hd, h⟩ := (D.one_letter hb hfin).mpr he
  apply remove_seed (ν := ν) (hforget.comp (hd.comp hchart))
  filter_upwards [hc, h, hf] with x hx hy hz
  simp only [Function.comp_apply, hx, hy, hz]

end FlagRecovery.Decoder
end
