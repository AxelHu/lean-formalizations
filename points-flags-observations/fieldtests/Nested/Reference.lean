import Nested.Dimension

/-! # Independent references and the conditional law of a head -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Nested
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past

section Base

open Past
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {d k l : ℕ} {f : Ξ × Y → Block d} {X : Ξ × (ℕ → A) → Frame d}
    {R P : Ξ × A → Ξ} {H : Form d (Ξ × A)} {e : Block d} {q : Rates k} {s t g : ℝ}

def reference (a : Code p ν ξ R) (hP : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1) :
    Record (ν.prod (iid p)) Prod.fst (walk R) letter :=
  let C : FlagRecovery.Decoder.Chart ν p R Prod.fst :=
    { observable := measurable_fst
      read := id
      map_read := measurable_id
      seed := ae_of_all _ (fun _ ↦ rfl)
      push := P
      map_push := hP
      forward := (a.backward hinv).mono fun _ h ↦ h.symm
      pull := R
      map_pull := a.measurable
      backward := ae_of_all _ (fun _ ↦ rfl) }
  C.record a.measurable a.stationary

omit [StandardBorelSpace A] [Nonempty A] [IsProbabilityMeasure ν]
  [StandardBorelSpace Ξ] [Nonempty Ξ] in
theorem sections {Z : Ξ × (ℕ → A) → Block k} {D : ℝ} (hz : Measurable Z)
    (h : ∀ κ : Kernel Ξ (Block k), IsMarkovKernel κ →
      ∀ᵐ x ∂ν.prod (iid p), Mesh.Lower (κ x.1) id D (Z x)) :
    ∀ᵐ x ∂ν.prod (iid p), Mesh.Lower (iid p) (fun w ↦ Z (x.1,w)) D x.2 := by
  let κ := (Kernel.id ×ₖ Kernel.const Ξ (iid p)).map Z
  filter_upwards [h κ (Kernel.IsMarkovKernel.map _ hz)] with x hx
  rw [show κ x.1 = _ from transform_sample _ hz x.1] at hx
  intro s hs
  filter_upwards [hx s hs] with r hr
  have hm : Measurable (fun t ↦ Z (x.1,t)) := hz.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hm
    (measurableSet_lt (measurable_id.dist measurable_const) measurable_const)] at hr
  exact hr

end Base

section Independent

variable {Ξ A Ω B : Type*} [MeasurableSpace Ξ] [MeasurableSpace A] [MeasurableSpace Ω]
    [MeasurableSpace B] {ν : Measure Ξ} [IsProbabilityMeasure ν] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : Ω → A} {b : Ω → B} {v : Ω → Ξ}

lemma flip (ha : Measurable a) (hb : Measurable b) :
    Probe.info μ a b = Probe.info μ b a := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) ha.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hb.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (ha.prodMk hb).aemeasurable
  unfold Probe.info
  rw [← embed_kl (MeasurableEquiv.prodComm (α := A) (β := B)).measurableEmbedding]
  change klDiv ((μ.map _).map Prod.swap) (((μ.map a).prod (μ.map b)).map Prod.swap) = _
  rw [Measure.prod_swap,Measure.map_map measurable_swap (ha.prodMk hb)]
  rfl

variable [StandardBorelSpace A] [Nonempty A]

lemma no_change (ha : Measurable a)
    (h : μ.map (fun x ↦ (v x,a x)) = (μ.map v).prod (μ.map a)) :
    (posterior μ v a) =ᵐ[μ.map v] Kernel.const Ξ (μ.map a) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) ha.aemeasurable
  apply Kernel.ae_eq_of_compProd_eq
  rw [Measure.compProd_const,← joint_posterior ha,h]

lemma drop (ha : Measurable a) (hv : Measurable v) (hb : Measurable b)
    (h : μ.map (fun x ↦ (v x,a x)) = (μ.map v).prod (μ.map a)) :
    Wagers.channel μ v b a (posterior μ v a) = Probe.info μ a (fun x ↦ (v x,b x)) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) ha.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (hv.prodMk hb).aemeasurable
  rw [flip ha (hv.prodMk hb)]
  unfold Wagers.channel Probe.info Wagers.independent
  dsimp only
  rw [Measure.fst_map_prodMk ha,← Measure.compProd_const]
  congr 1
  apply Measure.compProd_congr
  have he : ∀ᵐ y ∂(μ.map (fun x ↦ (v x,b x))).map Prod.fst, posterior μ v a y = μ.map a := by
    rw [Measure.map_map measurable_fst (hv.prodMk hb)]
    exact no_change ha h
  exact ae_of_ae_map measurable_fst.aemeasurable he

end Independent

section Reports

open Past
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {d k l : ℕ} {f : Ξ × Y → Block d} {X : Ξ × (ℕ → A) → Frame d}
    {R P : Ξ × A → Ξ} {H : Form d (Ξ × A)} {e : Block d} {q : Rates k} {s t g : ℝ}
open Likelihood

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Ξ] [Nonempty Ξ] in
lemma independent_letter (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (p : Measure A) [IsProbabilityMeasure p] :
    (ν.prod (iid p)).map (fun x ↦ (x.1,letter x)) =
      ((ν.prod (iid p)).map Prod.fst).prod ((ν.prod (iid p)).map letter) := by
  change (ν.prod (iid p)).map (observation first) =
    ((ν.prod (iid p)).map Prod.fst).prod ((ν.prod (iid p)).map (first ∘ Prod.snd))
  rw [keep_law ν measurable_first,Measure.map_fst_prod,measure_univ,one_smul,
    second_law ν measurable_first]

omit [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Ξ] [Nonempty Ξ] in
lemma report (hf : Measurable f) (hv : Measurable v) (hk : k ≤ d) :
    info (ν.prod (iid p)) Prod.fst letter (point f v) hk =
      Probe.info (ν.prod (iid p)) letter (fun x ↦ (x.1,head hk f v x)) :=
  drop measurable_letter measurable_fst (head_m hk hf hv) (independent_letter ν p)

set_option maxHeartbeats 1500000 in
omit [StandardBorelSpace Y] [Nonempty Y] in
theorem heads (hf : Measurable f) (hv : Measurable v) (hs : 0 < s)
    (hx : BorelFrame X) (a : Code p ν ξ R)
    (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (he' : StrictMono e) (hp : ∀ i, 0 < e i)
    (hsub : s < prefixSum e (le_refl d))
    (hI : ∀ (k : ℕ) (_ : 0 < k) (hk : k ≤ d),
      ENNReal.ofReal (min s (prefixSum e hk)) ≤
        Probe.info (ν.prod (iid p)) letter (fun x ↦ (x.1,head hk f v x)))
    (hk : 0 < k) (h : k ≤ d) :
    ∀ᵐ x ∂ν.prod (iid p), Mesh.Lower (iid p) (fun w ↦ head h f v (x.1,w))
      (min (k:ℝ) (lyapunov e s)) x.2 := by
  apply sections (head_m h hf hv)
  intro κ hκ
  refine sharp (Z := point f v) (L := H) (reference a hInv hinv) a.ergodic
    (hf.comp (measurable_fst.prodMk (hv.comp measurable_snd))) hx
    (hstep.mono fun _ h ↦ ⟨h.first,h.link,h.point⟩) hint hmean he' hp hs hsub ?_ hk h κ
  intro j hj h
  rw [report hf hv]
  exact hI j hj h

end Reports

end Nested
end
