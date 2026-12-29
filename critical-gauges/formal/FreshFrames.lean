import WordBills
import Mathlib.Probability.Independence.Basic

/-! Uniform control of fresh tails for a compact family of changing frames. -/
noncomputable section
open MeasureTheory Measure ProbabilityTheory Filter Topology Set
open scoped ENNReal
namespace Critical.Selected

variable {R T : Type*} [MeasurableSpace R] [MeasurableSpace T]
  {ν : Measure T} [IsProbabilityMeasure ν]

def failure (ν : Measure T) (G : ℕ → Set (R × T)) (k : ℕ) :=
  ⨆ r, ν (Prod.mk r ⁻¹' (G k)ᶜ)

theorem vanishing {A : ℕ → Set T} (meas : ∀ n, MeasurableSet (A n))
    (absent : ∀ᵐ t ∂ν, ∀ᶠ n in atTop, t ∉ A n) :
    Tendsto (fun i => ν (A i)) atTop (𝓝 0) := by
  let D (n : ℕ) := ⋃ m ≥ n, A m
  have mono : Antitone D := by
    intro i j hij
    exact iUnion₂_mono' (fun m hm => ⟨m,hij.trans hm,Subset.rfl⟩)
  have zero : ν (⋂ n, D n) = 0 := by
    suffices h : ∀ᵐ t ∂ν, t ∉ ⋂ n, D n by simpa only [not_not, setOf_mem_eq] using ae_iff.mp h
    filter_upwards [absent] with t ht hit
    obtain ⟨n,hn⟩ := eventually_atTop.mp ht
    obtain ⟨m,hm,mem⟩ := mem_iUnion₂.mp (mem_iInter.mp hit n)
    exact hn m hm mem
  have top := tendsto_measure_iInter_atTop (μ := ν) (s := D)
    (fun _ => (MeasurableSet.iUnion fun i => MeasurableSet.iUnion
      fun _ => meas i).nullMeasurableSet) mono ⟨0,measure_ne_top _ _⟩
  rw [zero] at top
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
    (fun _ => bot_le) fun i => measure_mono (fun _ hx => mem_iUnion₂.mpr ⟨i,le_rfl,hx⟩)

variable [TopologicalSpace R] [FirstCountableTopology R] [CompactSpace R]

/-- In every frame the limiting chart is defined almost surely. Openness in
the frame variable suffices; no quantitative boundary estimate is needed. -/
theorem uniform_frame {G : ℕ → Set (R × T)} (m : ∀ k, MeasurableSet (G k))
    (inc : Monotone G) (op : ∀ k t, IsOpen {r | (r,t) ∈ G k})
    (cell : ∀ r, ∀ᵐ t ∂ν, ∃ k, (r,t) ∈ G k) :
    Tendsto (failure ν G) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε he
  by_contra h
  have bad (i : ℕ) : ∃ n ≥ i, ∃ r, ε < ν (Prod.mk r ⁻¹' (G n)ᶜ) := by
    have freq := frequently_atTop.mp (not_eventually.mp h) i
    obtain ⟨n,hn,hf⟩ := freq
    exact ⟨n,hn,lt_iSup_iff.mp (lt_of_not_ge hf)⟩
  choose n hn r hr using bad
  obtain ⟨a,_,φ,strict,conv⟩ := isCompact_univ.tendsto_subseq
    (fun i => mem_univ (r i))
  let D (i : ℕ) := Prod.mk (r (φ i)) ⁻¹' (G (n (φ i)))ᶜ
  have vanish : Tendsto (fun i => ν (D i)) atTop (𝓝 0) := by
    apply vanishing fun _ => (m _).compl.preimage measurable_prodMk_left
    filter_upwards [cell a] with t ht
    obtain ⟨k,hk⟩ := ht
    have nb := conv.eventually ((op k t).eventually_mem (show a ∈ {b | (b,t) ∈ G k} from hk))
    filter_upwards [nb,eventually_ge_atTop k] with i hi big
    exact fun no => no (inc (big.trans ((strict.id_le i).trans (hn _))) hi)
  obtain ⟨i,hi⟩ := (vanish.eventually (gt_mem_nhds he)).exists
  exact (hr (φ i)).not_ge hi.le

omit [TopologicalSpace R] [FirstCountableTopology R] [CompactSpace R] in
theorem fresh_tail {X P : Type*} [MeasurableSpace X] [MeasurableSpace P]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {p : X → P} {t : X → T} (mp : Measurable p) (mt : Measurable t)
    (ind : IndepFun p t μ) (law : μ.map t = ν)
    {frame : P → R} (mf : Measurable frame)
    {A : Set P} (mA : MeasurableSet A)
    {G : ℕ → Set (R × T)} {k : ℕ} (mG : MeasurableSet (G k)) :
    μ (p ⁻¹' A ∩ {x | (frame (p x), t x) ∈ G k}ᶜ) ≤ μ (p ⁻¹' A) * failure ν G k := by
  let D : Set (P × T) := Prod.fst ⁻¹' A ∩ (fun z => (frame z.1,z.2)) ⁻¹' (G k)ᶜ
  have md : MeasurableSet D := (mA.preimage measurable_fst).inter
    (mG.compl.preimage ((mf.comp measurable_fst).prodMk measurable_snd))
  change μ ((fun x => (p x,t x)) ⁻¹' D) ≤ _
  rw [← Measure.map_apply (mp.prodMk mt) md,
    (indepFun_iff_map_prod_eq_prod_map_map mp.aemeasurable mt.aemeasurable).mp ind,
    law,Measure.prod_apply md]
  calc
    _ ≤ ∫⁻ y, A.indicator (fun _ => failure ν G k) y ∂μ.map p := by
      apply lintegral_mono
      intro y
      change ν (Prod.mk y ⁻¹' D) ≤ _
      by_cases h : y ∈ A
      · rw [indicator_of_mem h]
        exact (measure_mono (show Prod.mk y ⁻¹' D ⊆ Prod.mk (frame y) ⁻¹' (G k)ᶜ
          from fun _ hx => hx.2)).trans (le_iSup (fun r => ν (Prod.mk r ⁻¹' (G k)ᶜ)) (frame y))
      · have eq : Prod.mk y ⁻¹' D = ∅ := eq_empty_of_forall_notMem fun _ ht => h ht.1
        rw [eq,measure_empty]; exact bot_le
    _ = _ := by
      rw [lintegral_indicator mA,setLIntegral_const,Measure.map_apply mp mA,mul_comm]

end Critical.Selected
