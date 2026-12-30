import BinaryExperiments

/-! ### PairProcessing -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y]

/-- Forgetting a coordinate cannot increase relative entropy. -/
theorem process (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → Y} (hf : Measurable f) :
    klDiv (μ.map f) (ν.map f) ≤ klDiv μ ν := by
  let r := fun x ↦ (f x, x)
  have hr : MeasurableEmbedding r := by
    apply Measurable.measurableEmbedding (by unfold r; fun_prop)
    intro x y h
    exact congrArg Prod.snd h
  have he : (μ.map r) = μ.map f ⊗ₘ posterior μ f id := joint_posterior measurable_id
  have he' : (ν.map r) = ν.map f ⊗ₘ posterior ν f id := joint_posterior measurable_id
  rw [← embed_kl hr μ ν, he, he', klDiv_compProd_eq_add]
  exact le_add_right le_rfl

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairDrop -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω X Y W A B : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace W] [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Y} {w : Ω → W} {a : Ω → A} {T : Ω → Ω}

/-- A deterministic postprocessing of the parameter cannot increase
the error of a reference predictor which uses only that postprocessing. -/
theorem drop_given [StandardBorelSpace X] {u : Ω → X}
    (hv : Measurable v) (hw : Measurable w) {f : Y → X} (hf : Measurable f)
    (he : ∀ᵐ x ∂μ, f (v x) = u x) (K : Kernel X W) [IsMarkovKernel K] :
    given μ u w K ≤ given μ v w (K.comap f hf) := by
  let m := fun p : Y × W ↦ (f p.1,p.2)
  have hm : Measurable m := (hf.comp measurable_fst).prodMk measurable_snd
  have h1 : (μ.map fun x ↦ (v x,w x)).map m = μ.map fun x ↦ (u x,w x) := by
    rw [Measure.map_map hm (hv.prodMk hw)]
    exact Measure.map_congr (he.mono fun _ hx ↦ Prod.ext hx rfl)
  have h2 : (μ.map v ⊗ₘ K.comap f hf).map m = μ.map u ⊗ₘ K := by
    refine (change_record (μ.map v) K hf).trans ?_
    rw [Measure.map_map hf hv, Measure.map_congr (show f ∘ v =ᵐ[μ] u from he)]
  have h := process (μ.map fun x ↦ (v x,w x)) (μ.map v ⊗ₘ K.comap f hf) hm
  rw [h1,h2] at h
  exact h

omit [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] [Nonempty Y] in
theorem fresh_joint (h : Fresh μ v T a) (hv : Measurable v) (ht : Measurable T)
    (ha : Measurable a) (hw : Measurable w) :
    ∃ R : Kernel Y A, IsMarkovKernel R ∧
      (μ.map fun x ↦ (v (T x), a x)) = μ.map v ⊗ₘ R ∧
      (μ.map fun x ↦ ((v (T x), w (T x)), a x)) =
        (μ.map fun x ↦ (v x,w x)) ⊗ₘ R.comap Prod.fst measurable_fst := by
  obtain ⟨R,hR,hv',he⟩ := h
  refine ⟨R,hR,?_,?_⟩
  · have H := change_record μ R hv
    rw [← he, Measure.map_map (by fun_prop) (ht.prodMk ha)] at H
    exact H
  · let K : Kernel (Y × W) A := R.comap Prod.fst measurable_fst
    have H := change_record μ K (hv.prodMk hw)
    have eq : K.comap (fun x ↦ (v x,w x)) (hv.prodMk hw) = R.comap v hv := by
      ext p s
      rfl
    rw [eq, ← he, Measure.map_map (by fun_prop) (ht.prodMk ha)] at H
    exact H

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairFresh -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω X Y W A B : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace W] [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Y} {w : Ω → W} {a : Ω → A} {T : Ω → Ω}

variable [StandardBorelSpace A]

omit [Nonempty Y] [Nonempty W] in
theorem fresh_given (h : Fresh μ v T a) (hv : Measurable v) (ht : Measurable T)
    (ha : Measurable a) (hw : Measurable w) (K : Kernel Y W) [IsMarkovKernel K] :
    given μ (fun x ↦ (v (T x),a x)) (w ∘ T)
      (K.comap Prod.fst measurable_fst) = given μ v w K := by
  obtain ⟨R,hR,h1,h2⟩ := fresh_joint h hv ht ha hw
  have hf : MeasurableEmbedding (flipLast (Y := Y) (X := W) (Z := A)) :=
    measurable_flipLast.measurableEmbedding (Function.LeftInverse.injective
      (show Function.LeftInverse flipLast flipLast from fun _ ↦ rfl))
  have hm := embed_kl hf
    ((μ.map fun x ↦ (v x,w x)) ⊗ₘ R.comap Prod.fst measurable_fst)
    ((μ.map v ⊗ₘ K) ⊗ₘ R.comap Prod.fst measurable_fst)
  rw [exchange, klDiv_compProd_left, ← h2,
    Measure.map_map hf.measurable
      (show Measurable (fun x ↦ ((v (T x), w (T x)), a x)) by fun_prop), ← h1] at hm
  exact hm

variable {b : Y → B}

omit [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] [Nonempty Y]
  [StandardBorelSpace A] [IsFiniteMeasure μ] in
lemma fresh_of_factor (hv : Measurable v) (hb : Measurable b)
    (E : Record μ (b ∘ v) T a) : Fresh μ v T a := by
  obtain ⟨R, hR, _, he⟩ := E.fresh
  refine ⟨R.comap b hb, inferInstance, hv, ?_⟩
  rw [he]
  apply Measure.compProd_congr
  exact ae_of_all _ fun _ ↦ rfl

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairPushed -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω X Y W A B : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace W] [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Y} {w : Ω → W} {a : Ω → A} {T : Ω → Ω}

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace B]
    {b : Y → B} {F : Y × A → Y}

/-- The fine record is only pushed forward, while its base is reversible.
The exact identity for a reversible fine record becomes an upper bound. -/
theorem pushed_cost (hv : Measurable v) (hb : Measurable b)
    (E : Record μ (b ∘ v) T a) (hF : Measurable F)
    (h : ∀ᵐ x ∂μ, v x = F (v (T x),a x)) (hw : Measurable w) :
    given μ (fun x ↦ (v x,a x)) (w ∘ T) (nextPrior E hb w) ≤ relative μ v w hb := by
  let u := fun x ↦ (v (T x),a x)
  let f := fun p : Y × A ↦ (F p,p.2)
  have hu : Measurable u := (hv.comp E.shift).prodMk E.letter
  have hf : Measurable f := hF.prodMk measurable_snd
  have he : ∀ᵐ x ∂μ, f (u x) = (v x,a x) := h.mono fun _ hx ↦ Prod.ext hx.symm rfl
  refine (drop_given hu (hw.comp E.shift) hf he (nextPrior E hb w)).trans_eq ?_
  have hx := fresh_given (fresh_of_factor hv hb E) hv E.shift E.letter hw (prior μ v w hb)
  refine Eq.trans ?_ hx
  have hbase : ∀ᵐ p ∂μ.map u, E.pull (b (F p),p.2) = b p.1 := by
    have hm : MeasurableSet {p : Y × A | E.pull (b (F p),p.2) = b p.1} :=
      measurable_relation (show Measurable (fun p ↦ E.pull (b (F p),p.2)) from
        E.map_pull.comp ((hb.comp hF).prodMk measurable_snd))
        (show Measurable (fun p : Y × A ↦ b p.1) from hb.comp measurable_fst)
    rw [ae_map_iff hu.aemeasurable hm]
    filter_upwards [h, E.backward] with x hx h'
    change E.pull (b (F (v (T x),a x)), a x) = b (v (T x))
    rw [← hx]
    exact h'.symm
  have hk : μ.map u ⊗ₘ (nextPrior E hb w).comap f hf =
      μ.map u ⊗ₘ (prior μ v w hb).comap Prod.fst measurable_fst := by
    apply Measure.compProd_congr
    filter_upwards [hbase] with p hp
    simp only [prior, nextPrior, f, Kernel.comap_apply, hp]
  unfold given
  rw [hk]

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairForward -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω Y B A X : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace A] [MeasurableSpace X]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace B] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω} {a : Ω → A}
    {v : Ω → Y} {w : Ω → X} {b : Y → B}

variable {F : Y × A → Y}

theorem forward_pair (hv : Measurable v) (hb : Measurable b)
    (E : Record μ (b ∘ v) T a) (hF : Measurable F)
    (h : ∀ᵐ x ∂μ, v x = F (v (T x),a x)) (hw : Measurable w) :
    relative μ v (fun x ↦ (a x,w (T x))) hb ≤ relative μ v a hb + relative μ v w hb := by
  let e := (MeasurableEquiv.prodAssoc (α := Y) (β := A) (γ := X)).symm
  have hw' : Measurable (fun x ↦ w (T x)) := hw.comp E.shift
  change klDiv (μ.map fun x ↦ (v x, a x, w (T x)))
    (μ.map v ⊗ₘ prior μ v (fun x ↦ (a x,w (T x))) hb) ≤ _
  have he : (μ.map fun x ↦ (v x,a x,w (T x))).map e =
      μ.map fun x ↦ ((v x,a x),w (T x)) := by
    rw [Measure.map_map e.measurable
      (show Measurable (fun x ↦ (v x,a x,w (T x))) from hv.prodMk (E.letter.prodMk hw'))]
    rfl
  rw [← embed_kl e.measurableEmbedding, he, prior_law E hb hv hw, observation_gap,
    Measure.fst_map_prodMk hw']
  exact add_le_add le_rfl (pushed_cost hv hb E hF h hw)

theorem forward_prefix (hv : Measurable v) (hb : Measurable b)
    (E : Record μ (b ∘ v) T a) (hF : Measurable F)
    (h : ∀ᵐ x ∂μ, v x = F (v (T x),a x)) (n : ℕ) :
    relative μ v (takeWord n ∘ tape T a) hb ≤ n • relative μ v a hb := by
  have hm (j : ℕ) := (measurable_takeWord j).comp (measurable_tape E.shift E.letter)
  induction n with
  | zero => rw [zero_smul, relative_empty (hm 0) hb]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ A) 0
    have split : e ∘ (takeWord (n+1) ∘ tape T a) =
        fun x ↦ (a x, (takeWord n ∘ tape T a) (T x)) := by
      funext x
      apply Prod.ext
      · rfl
      · funext i
        change a (T^[(Fin.succAbove (0 : Fin (n+1)) i).val] x) = a (T^[i.val] (T x))
        rw [Fin.succAbove_zero, Fin.val_succ, Function.iterate_succ_apply]
    rw [← relative_embedding hv (hm (n+1)) hb e.measurableEmbedding, split, succ_nsmul, add_comm]
    exact (forward_pair hv hb E hF h (hm n)).trans (add_le_add le_rfl ih)

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairLossy -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z} {a : Ω → A}
    {c : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y] {T : Ω → Ω}
  {H : (Y × A) × Z → Z}

/-- A lossy target update still gives the sharp upper bound.
There is no recovery or invertibility hypothesis on the hidden coordinate. -/
theorem prefix_upper (D : Record μ v T a) (hg : Measurable g)
    (hH : Measurable H) (he : ∀ᵐ x ∂μ, H ((v (T x),a x),g (T x)) = g x) (n : ℕ) :
    excess μ v (takeWord n ∘ tape T a) g ≤ n • excess μ v a g := by
  have hw := (measurable_takeWord n).comp (measurable_tape D.shift D.letter)
  rw [← relative_excess D.observable hw hg, ← relative_excess D.observable D.letter hg]
  let F := fun p : (Y × Z) × A ↦ (D.push (p.1.1,p.2), H ((p.1.1,p.2),p.1.2))
  have hF : Measurable F := by have := D.map_push; unfold F; fun_prop
  apply forward_prefix (D.observable.prodMk hg) measurable_fst D hF _ n
  filter_upwards [D.forward,he] with x hx h
  exact Prod.ext hx h.symm

open Real

theorem survival_upper (D : Record μ v T a) (hg : Measurable g)
    (hH : Measurable H) (he : ∀ᵐ x ∂μ, H ((v (T x),a x),g (T x)) = g x)
    {E : Set (Y × (Z × Z))} (hE : MeasurableSet E)
    (h : excess μ v a g ≠ ∞) (n : ℕ)
    (hp : 0 < (dispersion μ (fun x ↦ (v x,takeWord n (tape T a x))) g
      (liftCost Prod.fst (event E))).toReal) :
    let p := (dispersion μ (fun x ↦ (v x,takeWord n (tape T a x))) g
      (liftCost Prod.fst (event E))).toReal
    exp (-((n : ℝ) * (excess μ v a g).toReal + binEntropy p) / p) ≤
      (dispersion μ v g (event E)).toReal := by
  have hx := prefix_upper D hg hH he n
  rw [nsmul_eq_mul] at hx
  have hfin := ENNReal.mul_ne_top (a := (n : ℝ≥0∞)) (by finiteness) h
  have hw := (measurable_takeWord n).comp (measurable_tape D.shift D.letter)
  have hs := survival D.observable hw hg hE (ne_top_of_le_ne_top hfin hx) hp
  have ht := ENNReal.toReal_mono hfin hx
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at ht
  exact le_trans (exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (add_le_add ht le_rfl)) hp.le)) hs

end PairCost

end FlagRecovery.Decoder
end
