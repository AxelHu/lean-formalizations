import PosteriorUpdates
import RelativeDecoding

/-! ### DecoderRecode -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y B X W : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace W] {f : X → W}

theorem map_output (μ : Measure Y) [IsFiniteMeasure μ] (κ : Kernel Y X) [IsMarkovKernel κ]
    (hf : Measurable f) :
    (μ ⊗ₘ κ).map (Prod.map id f) = μ ⊗ₘ κ.map f := by
  apply Measure.ext_prod
  intro S D hS hD
  rw [Measure.map_apply (measurable_id.prodMap hf) (hS.prod hD)]
  change (μ ⊗ₘ κ) (S ×ˢ (f ⁻¹' D)) = _
  rw [Measure.compProd_apply_prod hS (hf hD), Measure.compProd_apply_prod hS hD]
  exact lintegral_congr fun y ↦ (Kernel.map_apply' κ hf y hD).symm

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace W] [Nonempty W]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Y} {w : Ω → X} {b : Y → B}

theorem posterior_map (hv : Measurable v) (hw : Measurable w) (hf : Measurable f) :
    posterior μ v (f ∘ w) =ᵐ[μ.map v] (posterior μ v w).map f := by
  haveI := Kernel.IsMarkovKernel.map (posterior μ v w) hf
  let π := μ.map fun x ↦ (v x, (f ∘ w) x)
  have he : π = μ.map v ⊗ₘ (posterior μ v w).map f := by
    rw [← map_output _ _ hf, ← joint_posterior hw,
      Measure.map_map (measurable_id.prodMap hf) (hv.prodMk hw)]
    rfl
  change π.condKernel =ᵐ[μ.map v] _
  simp only [he]
  exact condKernel_compProd _ _

theorem prior_map (hv : Measurable v) (hw : Measurable w) (hb : Measurable b)
    (hf : Measurable f) :
    (μ.map v ⊗ₘ prior μ v w hb).map (Prod.map id f) =
      μ.map v ⊗ₘ prior μ v (f ∘ w) hb := by
  rw [map_output _ _ hf]
  apply Measure.compProd_congr
  have h := posterior_map (μ := μ) (hb.comp hv) hw hf
  rw [← Measure.map_map hb hv] at h
  filter_upwards [ae_of_ae_map hb.aemeasurable h] with y hy
  simp only [prior, Kernel.map_apply _ hf, Kernel.comap_apply]
  rw [hy, Kernel.map_apply _ hf]

theorem relative_embedding (hv : Measurable v) (hw : Measurable w) (hb : Measurable b)
    (hf : MeasurableEmbedding f) :
    relative μ v (f ∘ w) hb = relative μ v w hb := by
  have he : MeasurableEmbedding (Prod.map (id : Y → Y) f) := MeasurableEmbedding.id.prodMap hf
  change klDiv (μ.map fun x ↦ (v x, (f ∘ w) x)) (μ.map v ⊗ₘ prior μ v (f ∘ w) hb) =
    klDiv (μ.map fun x ↦ (v x, w x)) (μ.map v ⊗ₘ prior μ v w hb)
  rw [← prior_map hv hw hb hf.measurable, ← embed_kl he
    (μ.map fun x ↦ (v x, w x)) (μ.map v ⊗ₘ prior μ v w hb),
    Measure.map_map he.measurable (hv.prodMk hw)]
  rfl

end FlagRecovery.Decoder
end

/-! ### DecoderWord -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y B A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace A]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Y} {b : Y → B}

theorem relative_empty {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [Subsingleton X] {w : Ω → X} (hw : Measurable w) (hb : Measurable b) :
    relative μ v w hb = 0 := by
  unfold relative given
  rw [joint_posterior hw, klDiv_eq_zero_iff]
  apply Measure.compProd_congr
  filter_upwards with y
  ext s hs
  rcases Set.eq_empty_or_nonempty s with h | ⟨x, hx⟩
  · rw [h, measure_empty, measure_empty]
  have hu : s = Set.univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim x z ▸ hx
  rw [hu, measure_univ, measure_univ]

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] {T : Ω → Ω} {a : Ω → A}

/-- Conditional information in the actual first n letters. -/
theorem word_info (D : Record μ v T a) (E : Record μ (b ∘ v) T a) (hb : Measurable b)
    (n : ℕ) :
    relative μ v (takeWord n ∘ tape T a) hb = n • relative μ v a hb := by
  have hm (j : ℕ) := (measurable_takeWord j).comp (measurable_tape D.shift D.letter)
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
    rw [← relative_embedding D.observable (hm (n+1)) hb e.measurableEmbedding, split,
      relative_pair D E hb (hm n), ih, succ_nsmul, add_comm]

end FlagRecovery.Decoder
end

/-! ### DecoderChart -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {S A Y B : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace B]
    {ν : Measure S} [IsProbabilityMeasure ν] {p : Measure A} [IsProbabilityMeasure p]
    {R : S × A → S} {v : S × (ℕ → A) → Y}

/-- A coordinate chart on the space of the seed and the driving sequence. -/
structure Chart (ν : Measure S) (p : Measure A) [IsProbabilityMeasure p]
    (R : S × A → S) (v : S × (ℕ → A) → Y) where
  observable : Measurable v
  read : Y → S
  map_read : Measurable read
  seed : ∀ᵐ x ∂ν.prod (iid p), read (v x) = x.1
  push : Y × A → Y
  map_push : Measurable push
  forward : ∀ᵐ x ∂ν.prod (iid p), v x = push (v (walk R x), letter x)
  pull : Y × A → Y
  map_pull : Measurable pull
  backward : ∀ᵐ x ∂ν.prod (iid p), v (walk R x) = pull (v x, letter x)

variable [StandardBorelSpace A] [Nonempty A]

def Chart.record (D : Chart ν p R v) (hR : Measurable R)
    (hs : (ν.prod p).map R = ν) :
    Record (ν.prod (iid p)) v (walk R) letter where
  observable := D.observable
  shift := measurable_walk hR
  letter := measurable_letter
  fresh := fresh_seed ν p hR hs D.observable D.map_read D.seed
  push := D.push
  map_push := D.map_push
  forward := D.forward
  pull := D.pull
  map_pull := D.map_pull
  backward := D.backward

variable [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B]

/-- One may keep an entire mark sequence in the base. The word on the left uses
the actual first n coordinates of the product probability. -/
theorem Chart.prefix_info (D : Chart ν p R v) {b : Y → B} (hb : Measurable b)
    (E : Chart ν p R (b ∘ v)) (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (n : ℕ) :
    relative (ν.prod (iid p)) v (fun x ↦ takeWord n x.2) hb =
      n • relative (ν.prod (iid p)) v letter hb := by
  have he := word_info (D.record hR hs) (E.record hR hs) hb n
  have h : tape (walk R) letter = (Prod.snd : S × (ℕ → A) → ℕ → A) :=
    funext (tape_walk R)
  rw [h] at he
  exact he

end FlagRecovery.Decoder
end

/-! ### DecoderMarked -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {S A M B : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace M] [MeasurableSpace B]
    {ν : Measure S} [IsProbabilityMeasure ν] {p : Measure A} [IsProbabilityMeasure p]
    {R : S × A → S} {m : A → M}

def marked (m : A → M) (x : S × (ℕ → A)) : S × (ℕ → M) :=
  (x.1, fun i ↦ m (x.2 i))

@[fun_prop] lemma measurable_marked (hm : Measurable m) :
    Measurable (marked (S := S) m) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun i ↦
    hm.comp ((measurable_pi_apply i).comp measurable_snd))

/-- Reading all marks, including those of future letters, gives a two-sided
base chart. The seed update is inverted at the actual sample only. -/
def markedChart (hR : Measurable R) (hm : Measurable m)
    {F : S × A → S} (hF : Measurable F)
    (he : ∀ᵐ x ∂ν.prod (iid p), F (R (x.1, letter x), letter x) = x.1) :
    Chart ν p R (marked (S := S) m) where
  observable := measurable_marked hm
  read := Prod.fst
  map_read := measurable_fst
  seed := ae_of_all _ fun _ ↦ rfl
  push := fun q ↦ (F (q.1.1, q.2), prepend (m q.2) q.1.2)
  map_push := by
    apply Measurable.prodMk
    · exact hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    · exact measurable_prepend.comp ((hm.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
  forward := by
    filter_upwards [he] with x hx
    apply Prod.ext hx.symm
    funext i
    cases i <;> rfl
  pull := fun q ↦ (R (q.1.1, q.2), fun i ↦ q.1.2 (i+1))
  map_pull := (hR.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_pi_lambda _ fun i ↦
        (measurable_pi_apply (i+1)).comp (measurable_snd.comp measurable_fst))
  backward := ae_of_all _ fun _ ↦ rfl

variable [StandardBorelSpace A] [Nonempty A]

theorem walk_preserving (hR : Measurable R) (hs : (ν.prod p).map R = ν) :
    (ν.prod (iid p)).map (walk R) = ν.prod (iid p) := by
  obtain ⟨Q, hQ, hv, he⟩ := fresh_seed ν p hR hs
    (measurable_fst (α := S) (β := ℕ → A)) measurable_id (ae_of_all _ fun _ ↦ rfl)
  rw [← Measure.fst_map_prodMk measurable_letter, he, Measure.fst_compProd]

def Chart.copy {v v' : S × (ℕ → A) → B}
    (D : Chart ν p R v) (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (hv' : Measurable v') (h : v' =ᵐ[ν.prod (iid p)] v) : Chart ν p R v' := by
  have ht : ∀ᵐ x ∂ν.prod (iid p), v' (walk R x) = v (walk R x) := by
    have hh : v' =ᵐ[(ν.prod (iid p)).map (walk R)] v := by rw [walk_preserving hR hs]; exact h
    exact ae_of_ae_map (measurable_walk hR).aemeasurable hh
  refine ⟨hv', D.read, D.map_read, ?_, D.push, D.map_push, ?_, D.pull, D.map_pull, ?_⟩
  · filter_upwards [D.seed, h] with x hx hy
    rw [hy, hx]
  · filter_upwards [D.forward, h, ht] with x hx hy hz
    rw [hy, hz]
    exact hx
  · filter_upwards [D.backward, h, ht] with x hx hy hz
    rw [hy, hz]
    exact hx

end FlagRecovery.Decoder
end

/-! ### DecoderStatistic -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y B X W : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace W]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Y} {b : Y → B} {w : Ω → X}

/-- Reverse the roles of the test and the observation over the common base. -/
theorem relative_reverse (hv : Measurable v) (hw : Measurable w) (hb : Measurable b) :
    relative μ v w hb =
      klDiv (μ.map fun x ↦ (((b ∘ v) x, w x), v x))
        ((μ.map fun x ↦ ((b ∘ v) x, w x)) ⊗ₘ
          (posterior μ (b ∘ v) v).comap Prod.fst measurable_fst) := by
  unfold relative
  rw [refine_factor hv hw hb (v := b ∘ v) (ae_of_all _ fun _ ↦ rfl), refinedGiven,
    joint_posterior (v := b ∘ v) hv, exchange, ← joint_posterior hw]

/-- A sufficient statistic of the tested word preserves conditional information about
the actual observation. The reference and the statistic may be jointly continuous. -/
theorem statistic_cost [Nonempty B] [StandardBorelSpace W] [Nonempty W]
    (hv : Measurable v) (hw : Measurable w) (hb : Measurable b)
    {k : X → W} (hk : Measurable k) (κ : Kernel (B × W) Y) [IsMarkovKernel κ]
    (h : (μ.map fun x ↦ (((b ∘ v) x, w x), v x)) =
      (μ.map fun x ↦ ((b ∘ v) x, w x)) ⊗ₘ
        κ.comap (fun p ↦ (p.1, k p.2)) (by fun_prop)) :
    relative μ v w hb = relative μ v (k ∘ w) hb := by
  let r := fun p : B × X ↦ (p.1, k p.2)
  have hr : Measurable r := by unfold r; fun_prop
  let π := μ.map fun x ↦ ((b ∘ v) x, w x)
  let η : Kernel (B × W) Y := (posterior μ (b ∘ v) v).comap (Prod.fst : B × W → B) measurable_fst
  have hm := (hb.comp hv).prodMk hw
  have hπ : π.map r = μ.map fun x ↦ ((b ∘ v) x, (k ∘ w) x) := by
    unfold π
    rw [Measure.map_map hr hm]
    rfl
  have hc := change_record π κ hr
  unfold π at hc
  rw [← h, Measure.map_map (by fun_prop) (hm.prodMk hv)] at hc
  have hc' : (μ.map fun x ↦ (((b ∘ v) x, (k ∘ w) x), v x)) =
      π.map r ⊗ₘ κ := hc
  rw [relative_reverse hv hw hb, relative_reverse hv (hk.comp hw) hb, h, hc', ← hπ]
  exact pull_cost π hr κ η

end FlagRecovery.Decoder
end

/-! ### DecoderTransform -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω T Y W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [MeasurableSpace Y] [MeasurableSpace W] [MeasurableSpace Z]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {v : Ω → Y} {u : Ω → T} {g : Ω → Z}

/-- Postprocess a sample from a kernel with a function of the parameter and sample. -/
theorem transform_sample (κ : Kernel W T) [IsMarkovKernel κ] {H : W × T → Z}
    (hH : Measurable H) (r : W) :
    ((Kernel.id ×ₖ κ).map H) r = (κ r).map (fun t ↦ H (r, t)) := by
  rw [Kernel.map_apply _ hH, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map hH measurable_prodMk_left]
  rfl

/-- If the tail can be drawn from a statistic of the word and base, then so can
any observation obtained from that statistic and the tail. -/
theorem transform_prediction (hv : Measurable v) (hu : Measurable u)
    {f : Y → W} (hf : Measurable f) (κ : Kernel W T) [IsMarkovKernel κ]
    (h : (μ.map fun x ↦ (v x, u x)) = μ.map v ⊗ₘ κ.comap f hf)
    {H : W × T → Z} (hH : Measurable H)
    (he : ∀ᵐ x ∂μ, H (f (v x), u x) = g x) :
    (μ.map fun x ↦ (v x, g x)) = μ.map v ⊗ₘ ((Kernel.id ×ₖ κ).map H).comap f hf := by
  let φ := fun p : Y × T ↦ (p.1, H (f p.1, p.2))
  have hφ : Measurable φ := by unfold φ; fun_prop
  have eq : (μ.map fun x ↦ (v x, g x)) = (μ.map v ⊗ₘ κ.comap f hf).map φ := by
    rw [← h, Measure.map_map hφ (hv.prodMk hu)]
    apply Measure.map_congr
    filter_upwards [he] with x hx
    exact Prod.ext rfl hx.symm
  rw [eq]
  ext s hs
  rw [Measure.map_apply hφ hs, Measure.compProd_apply (hφ hs), Measure.compProd_apply hs]
  refine lintegral_congr fun y ↦ ?_
  rw [Kernel.comap_apply, Kernel.comap_apply, transform_sample κ hH,
      Measure.map_apply (show Measurable (fun t ↦ H (f y, t)) by fun_prop)
        (measurable_prodMk_left hs)]
  rfl

end FlagRecovery.Decoder
end

/-! ### DecoderTail -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω X T B C : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace T] [MeasurableSpace B] [MeasurableSpace C]
    [StandardBorelSpace T] [Nonempty T]
    {μ : Measure Ω} [IsFiniteMeasure μ] {w : Ω → X} {u : Ω → T}
    {P : Measure X} [IsFiniteMeasure P] {Q : Measure T} [IsFiniteMeasure Q]

omit [IsFiniteMeasure μ] in
theorem independent_tail (hw : Measurable w) (hu : Measurable u)
    (hi : (μ.map fun x ↦ (w x, u x)) = P.prod Q)
    {c : T → C} (hc : Measurable c) :
    (μ.map fun x ↦ ((c (u x), w x), u x)) =
      (μ.map fun x ↦ (c (u x), w x)) ⊗ₘ
        (posterior Q c id).comap Prod.fst measurable_fst := by
  have he : (μ.map fun x ↦ ((c (u x), w x), u x)) =
      separate P (Q.map fun t ↦ (c t, id t)) := by
    have eq := Measure.map_prod_map P Q measurable_id (hc.prodMk measurable_id)
    rw [Measure.map_id, ← hi] at eq
    rw [separate, eq, Measure.map_map (by fun_prop)
      (measurable_id.prodMap (hc.prodMk measurable_id)),
      Measure.map_map (by fun_prop) (hw.prodMk hu)]
    rfl
  rw [joint_posterior measurable_id, separate_kernel] at he
  have hr := congrArg Measure.fst he
  rw [Measure.fst_map_prodMk hu, Measure.fst_compProd] at hr
  rw [hr, he]

theorem merged_tail (hw : Measurable w) (hu : Measurable u)
    (hi : (μ.map fun x ↦ (w x, u x)) = P.prod Q)
    {c : T → C} (hc : Measurable c) {glue : X × C → B} (hm : Measurable glue)
    {read : B → C} (hr : Measurable read) (hi' : ∀ x y, read (glue (x, y)) = y)
    {l : Ω → B} (hl : ∀ᵐ x ∂μ, glue (w x, c (u x)) = l x) :
    (μ.map fun x ↦ ((l x, w x), u x)) = (μ.map fun x ↦ (l x, w x)) ⊗ₘ
      (posterior Q c id).comap (fun p ↦ read p.1) (by fun_prop) := by
  let f := fun p : C × X ↦ (glue (p.2, p.1), p.2)
  have hf : Measurable f := by unfold f; fun_prop
  let κ := posterior Q c id
  have hk : (κ.comap (fun p : B × X ↦ read p.1) (by fun_prop)).comap f hf =
      κ.comap Prod.fst measurable_fst := by
    ext y s hs
    simp only [Kernel.comap_apply, f, hi']
  have he := change_record (μ.map fun x ↦ (c (u x), w x))
    (κ.comap (fun p : B × X ↦ read p.1) (by fun_prop)) hf
  have hv : Measurable (fun x ↦ (c (u x), w x)) := (hc.comp hu).prodMk hw
  have hj := independent_tail hw hu hi hc
  unfold κ at he hk
  rw [hk, ← hj, Measure.map_map (by fun_prop) (hv.prodMk hu), Measure.map_map hf hv] at he
  have eq : (μ.map (f ∘ fun x ↦ (c (u x), w x))) = μ.map fun x ↦ (l x, w x) := by
    apply Measure.map_congr
    filter_upwards [hl] with x hx
    exact Prod.ext hx rfl
  rw [eq] at he
  refine Eq.trans ?_ he
  apply Measure.map_congr
  filter_upwards [hl] with x hx
  exact Prod.ext (Prod.ext hx.symm rfl) rfl

end FlagRecovery.Decoder
end

/-! ### DecoderTailStatistic -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω X T Y B C W : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace T] [MeasurableSpace Y] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace W] [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace T]
    [Nonempty T] [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]
    [StandardBorelSpace W] [Nonempty W]
    {μ : Measure Ω} [IsFiniteMeasure μ] {w : Ω → X} {u : Ω → T} {v : Ω → Y}
    {P : Measure X} [IsFiniteMeasure P] {Q : Measure T} [IsFiniteMeasure Q]

/-- The coarse base retains the visible part of the tail. The observation can use
the word only through a statistic and this base. Then the statistic retains all the
conditional information. It need not remember the marks carried by the word. -/
theorem statistic_of_tail (hw : Measurable w) (hu : Measurable u)
    (hi : (μ.map fun x ↦ (w x, u x)) = P.prod Q)
    {c : T → C} (hc : Measurable c) {glue : X × C → B} (hm : Measurable glue)
    {read : B → C} (hr : Measurable read) (hi' : ∀ x y, read (glue (x, y)) = y)
    (hv : Measurable v) {b : Y → B} (hb : Measurable b)
    (hl : ∀ᵐ x ∂μ, glue (w x, c (u x)) = b (v x))
    {k : X → W} (hk : Measurable k)
    {H : (B × W) × T → Y} (hH : Measurable H)
    (he : ∀ᵐ x ∂μ, H ((b (v x), k (w x)), u x) = v x) :
    relative μ v w hb = relative μ v (k ∘ w) hb := by
  let r := fun p : B × X ↦ (p.1, k p.2)
  have hmr : Measurable r := by unfold r; fun_prop
  let κ : Kernel (B × W) T := (posterior Q c id).comap
    (fun p : B × W ↦ read p.1) (by fun_prop)
  haveI : IsMarkovKernel κ := by unfold κ; infer_instance
  let v' := fun x ↦ ((b ∘ v) x, w x)
  have hv' : Measurable v' := (hb.comp hv).prodMk hw
  have hx : (μ.map fun x ↦ (v' x, u x)) = μ.map v' ⊗ₘ κ.comap r hmr :=
    merged_tail hw hu hi hc hm hr hi' (l := b ∘ v) hl
  haveI := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ κ) hH
  exact statistic_cost hv hw hb hk ((Kernel.id ×ₖ κ).map H)
    (transform_prediction hv' hu hmr κ hx hH he)

end FlagRecovery.Decoder
end
