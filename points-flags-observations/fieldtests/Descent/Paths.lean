import Descent.Information

/-! # Descent of late readings and passage back to the raw tail -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Descent
open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical

section Late

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable {Y : Type*} [MeasurableSpace Y] {y : (ℕ → G) → Y}
variable [Monoid G] {M : Type*} [MeasurableSpace M] {m : A → M} {r : G → M}
    {v : (ℕ → A) → Y}
omit [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace M] in
theorem view_steps (hr : ∀ a, m a = r (L a)) (n : ℕ) (w : ℕ → A) :
    view L m n w = view id r n (steps L w) := by
  apply Prod.ext
  · exact funext fun i => hr (w i)
  rfl

theorem lift_late (hL : MeasurePreserving L p q) (hr : ∀ a, m a = r (L a))
    (hy : Late q id r y) : Late p L m (y ∘ steps L) := by
  refine ⟨hy.1.comp (steps_law hL).measurable,?_⟩
  intro n
  obtain ⟨f,hf,he⟩ := hy.2 n
  refine ⟨f,hf,?_⟩
  filter_upwards [(steps_law hL).quasiMeasurePreserving.ae he] with w hw
  rw [view_steps hr]
  exact hw

/-- A single test on the step sequence represents every time version.
This argument also covers nontrivial marks which factor through the step. -/
theorem descend_late [MeasurableMul₂ G] [MeasurableEq Y]
    (hL : MeasurePreserving L p q) (hr : Measurable r)
    (hm : ∀ a, m a = r (L a)) (hv : Late p L m v) :
    ∃ y : (ℕ → G) → Y, Late q id r y ∧ ∀ᵐ w ∂iid p, v w = y (steps L w) := by
  obtain ⟨d,hd,h₀⟩ := hv.2 0
  let Y' := d ∘ view (id : G → G) r 0
  have hy : Measurable Y' := hd.comp (measurable_view measurable_id hr 0)
  have e : ∀ᵐ w ∂iid p, v w = Y' (steps L w) := by
    filter_upwards [h₀] with w hw
    rw [view_steps hm] at hw
    exact hw.symm
  refine ⟨Y',⟨hy,?_⟩,e⟩
  intro n
  obtain ⟨f,hf,he⟩ := hv.2 n
  refine ⟨f,hf,port_eq (steps_law hL) (hf.comp (measurable_view measurable_id hr n)) hy ?_⟩
  filter_upwards [he,e] with w hw hz
  rw [view_steps hm] at hw
  exact hw.trans hz

end Late

section Rate

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable {Y : Type*} [MeasurableSpace Y] {y : (ℕ → G) → Y}
variable [Monoid G] {M : Type*} [MeasurableSpace M] {m : A → M} {r : G → M}
    {v : (ℕ → A) → Y}
variable [MeasurableMul₂ G] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace G]
    [MeasurableSingletonClass M] [Subsingleton M]
/-- For trivial marks, repeated labels change neither the available
late tests nor their information costs. No finiteness assumption. -/
theorem rate_eq (hL : MeasurePreserving L p q) (hm : Measurable m) (hr : Measurable r) :
    rate p L m = rate q id r := by
  have he : ∀ a, m a = r (L a) := fun _ => Subsingleton.elim _ _
  unfold FlagRecovery.PositionTail.rate
  apply le_antisymm
  · refine iSup_le fun f => iSup_le fun hf => ?_
    obtain ⟨u,hu,h⟩ := descend_late hL hr he hf
    exact le_iSup_of_le u (le_iSup_of_le hu (excess_eq hL hm hr hf.1 hu.1 h).le)
  refine iSup_le fun u => iSup_le fun hu => ?_
  have hf := lift_late hL he hu
  exact le_iSup_of_le _ (le_iSup_of_le hf
    (excess_eq hL hm hr hf.1 hu.1 (ae_of_all _ fun _ => rfl)).ge)

end Rate

section Event

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable {Y : Type*} [MeasurableSpace Y] {y : (ℕ → G) → Y}
variable [Monoid G] {M : Type*} [MeasurableSpace M] {m : A → M} {r : G → M}
    {v : (ℕ → A) → Y}
variable [MeasurableMul₂ G] {E : Set (ℕ → A)}
/-- Position-tail events descend exactly, allowing a different version
at every time. The event downstairs may be chosen Borel. -/
theorem tail_steps (hL : MeasurePreserving L p q) (hm : Measurable m) (hr : Measurable r)
    (h : ∀ a, m a = r (L a)) :
    tail_event p L m E ↔ ∃ B : Set (ℕ → G), MeasurableSet B ∧
      tail_event q id r B ∧ ∀ᵐ w ∂iid p, w ∈ E ↔ steps L w ∈ B := by
  constructor
  · intro ht
    obtain ⟨f,hf,he⟩ := event_code hL.measurable hm ht
    obtain ⟨u,hu,h'⟩ := descend_late hL hr h hf
    refine ⟨u ⁻¹' {1},hu.1 (measurableSet_singleton _),?_,?_⟩
    · intro n
      obtain ⟨d,hd,hd'⟩ := hu.2 n
      refine ⟨d ⁻¹' {1},hd (measurableSet_singleton _),?_⟩
      filter_upwards [hd'] with w hw
      simp only [mem_preimage,hw]
    filter_upwards [he,h'] with w hw hx
    simpa only [mem_preimage,mem_singleton_iff,← hx] using hw
  rintro ⟨B,_,ht,he⟩ n
  obtain ⟨S,hS,hs⟩ := ht n
  refine ⟨S,hS,?_⟩
  filter_upwards [he,(steps_law hL).quasiMeasurePreserving.ae hs] with w hw hz
  rw [view_steps h]
  exact hw.trans hz

theorem lift_events (hL : MeasurePreserving L p q) (hm : Measurable m) (hr : Measurable r)
    (h : ∀ a, m a = r (L a)) (hv : Late p L m v)
    (he : ∀ᵐ w ∂iid p, v w = y (steps L w))
    (ht : ∀ B : Set (ℕ → G), tail_event q id r B ↔ seen q (visible r y) B)
    (E : Set (ℕ → A)) : tail_event p L m E ↔ seen p (visible m v) E := by
  refine ⟨?_,late_event hv⟩
  intro hE
  obtain ⟨B,_,hb,hb'⟩ := (tail_steps hL hm hr h).mp hE
  obtain ⟨S,hS,hs⟩ := (ht B).mp hb
  refine ⟨S,hS,?_⟩
  filter_upwards [he,hb',(steps_law hL).quasiMeasurePreserving.ae hs] with w hw hz hx
  have he' : visible m v w = visible r y (steps L w) :=
    Prod.ext (funext fun i => h (w i)) hw
  rw [he']
  exact hz.trans hx

end Event

section Project

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable {Y : Type*} [MeasurableSpace Y] {y : (ℕ → G) → Y}
variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace G]
    {v : (ℕ → A) → Y} {T : Set A}
/-- Even if the full set or its image is not assumed Borel, almost
every target has a good preimage. -/
theorem image_full (hL : MeasurePreserving L p q) (ht : ∀ᵐ a ∂p, a ∈ T) :
    ∀ᵐ g ∂q, g ∈ L '' T := by
  letI := upgradeStandardBorel G
  let f := fun a => (L a,a)
  have h : Measurable f := hL.measurable.prodMk measurable_id
  let K := ((p.map f).condKernel)
  have he : q ⊗ₘ K = p.map f := by
    have hu := Measure.disintegrate (p.map f) K
    have hf : (p.map f).fst = q := by
      rw [← hL.map_eq]
      exact Measure.fst_map_prodMk measurable_id
    rwa [hf] at hu
  have ha : ∀ᵐ x ∂q ⊗ₘ K, x.2 ∈ T ∧ L x.2 = x.1 := by
    rw [he]
    have ht' : ∀ᵐ x ∂p.map f, x.2 ∈ T := by
      have hm : MeasurePreserving Prod.snd (p.map f) p :=
        ⟨measurable_snd,by rw [Measure.map_map measurable_snd h]; exact Measure.map_id⟩
      exact hm.quasiMeasurePreserving.ae ht
    apply ht'.and
    apply (ae_map_iff h.aemeasurable (measurableSet_eq_fun
      (hL.measurable.comp measurable_snd) measurable_fst)).mpr
    exact ae_of_all _ fun _ => rfl
  filter_upwards [Measure.ae_ae_of_ae_compProd ha] with g hg
  obtain ⟨a,hg'⟩ := hg.exists
  exact ⟨a,hg'⟩

variable [Monoid G] [MeasurableMul₂ G] [StandardBorelSpace Y] [Nonempty Y]
    [MulAction G Y] [MeasurableSMul₂ G Y]

omit [Nonempty A] [StandardBorelSpace G] in
theorem read_steps (hL : MeasurePreserving L p q)
    (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) :
    ∃ y : (ℕ → G) → Y, Measurable y ∧ (∀ᵐ w ∂iid p, v w = y (steps L w)) ∧
      ∀ᵐ u ∂iid q, y u = u 0 • y (tailSeq 1 u) := by
  letI := upgradeStandardBorel Y
  have hd := delayed (fun _ => ()) hv he
  obtain ⟨z,hz,ha⟩ := descend_late hL (r := fun _ => ()) measurable_const
    (fun _ => rfl) hd
  refine ⟨z,hz.1,ha,port_eq (steps_law hL) hz.1
    ((measurable_pi_apply 0).smul (hz.1.comp (measurable_tailSeq 1))) ?_⟩
  filter_upwards [ha,he,(shift_law p 1).quasiMeasurePreserving.ae ha] with w hw h' ht'
  rw [← hw,h',ht']
  rfl

end Project

end LocalTest.Masked.Descent
end
