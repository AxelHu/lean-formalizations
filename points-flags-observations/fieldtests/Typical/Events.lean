import Atlas.Recovery

/-! # High-probability estimates with measurable witnesses -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Typical

section Likely

open MeasureTheory LocalTest.Masked.Atlas
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p q : ℕ → Ω → Prop}
/-- High probability, witnessed by measurable inner sets.
No measurability of a chosen family of deterministic certificates is required. -/
def Likely (μ : Measure Ω) (p : ℕ → Ω → Prop) : Prop :=
  ∀ σ : ℝ, 0 < σ → ∀ᶠ n : ℕ in atTop, ∃ U : Set Ω, MeasurableSet U ∧
    μ.real Uᶜ ≤ σ ∧ ∀ w ∈ U, p n w

omit [IsFiniteMeasure μ] in
theorem Likely.of_eventually (h : ∀ᶠ n in atTop, ∀ w, p n w) : Likely μ p := by
  intro σ hσ
  filter_upwards [h] with n hn
  exact ⟨univ,MeasurableSet.univ,by simpa using hσ.le,fun w _ => hn w⟩

omit [IsFiniteMeasure μ] in
theorem Likely.mono (h : Likely μ p) (he : ∀ᶠ n in atTop, ∀ w, p n w → q n w) :
    Likely μ q := by
  intro σ hσ
  filter_upwards [h σ hσ,he] with n hn ht
  obtain ⟨U,hU,hu,hx⟩ := hn
  exact ⟨U,hU,hu,fun w hw => ht w (hx w hw)⟩

omit [IsFiniteMeasure μ] in
theorem Likely.both (hp : Likely μ p) (hq : Likely μ q) :
    Likely μ (fun n w => p n w ∧ q n w) := by
  intro σ hσ
  filter_upwards [hp _ (half_pos hσ),hq _ (half_pos hσ)] with n hn hm
  obtain ⟨U,hU,hu,hx⟩ := hn
  obtain ⟨V,hV,hv,hy⟩ := hm
  refine ⟨U ∩ V,hU.inter hV,?_,fun w hw => ⟨hx w hw.1,hy w hw.2⟩⟩
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (by linarith)

omit [IsFiniteMeasure μ] in
theorem Likely.all {I : Type*} [Fintype I] {f : I → ℕ → Ω → Prop}
    (h : ∀ i, Likely μ (f i)) : Likely μ (fun n w => ∀ i, f i n w) := by
  classical
  suffices ∀ S : Finset I, Likely μ (fun n w => ∀ i ∈ S, f i n w) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact Likely.of_eventually (Eventually.of_forall (by simp))
  | @insert i S _ ih =>
    simpa using (h i).both ih

theorem Likely.of_ae (hm : ∀ n, MeasurableSet {w | p n w})
    (h : ∀ᵐ w ∂μ, ∀ᶠ n in atTop, p n w) : Likely μ p := by
  let D (n : ℕ) := ⋃ k ≥ n, {w | ¬ p k w}
  have hD (n) : MeasurableSet (D n) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => (hm k).compl
  have hd : Antitone D := by
    intro n m hnm
    exact iUnion_mono fun k => iUnion_mono' fun h' => ⟨hnm.trans h',Subset.rfl⟩
  have hn : μ (⋂ n, D n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h] with w hw
    obtain ⟨n,hn⟩ := eventually_atTop.mp hw
    intro hh
    obtain ⟨k,hk⟩ := mem_iUnion.mp (mem_iInter.mp hh n)
    obtain ⟨hk',hk''⟩ := mem_iUnion.mp hk
    exact hk'' (hn k hk')
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hD n).nullMeasurableSet)
    hd ⟨0,measure_ne_top _ _⟩
  rw [hn] at ht
  have hl : Tendsto (fun n => μ.real (D n)) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp ht
  intro σ hσ
  filter_upwards [hl.eventually (gt_mem_nhds hσ)] with n hn'
  refine ⟨(D n)ᶜ,(hD n).compl,by rw [compl_compl]; exact le_of_lt hn',?_⟩
  intro w hw
  by_contra hf
  exact hw (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨le_rfl,hf⟩⟩)

end Likely

section Control

open MeasureTheory
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : ℝ → ℕ → Ω → Prop}
/-- A single finite upper scale works at all word lengths, up to
any prescribed exceptional probability. For convenience every larger
scale must work on the same set. -/
def Controlled (μ : Measure Ω) (p : ℝ → ℕ → Ω → Prop) : Prop :=
  ∀ σ : ℝ, 0 < σ → ∃ b : ℝ, 1 ≤ b ∧ ∀ n : ℕ, ∃ U : Set Ω, MeasurableSet U ∧
    μ.real Uᶜ ≤ σ ∧ ∀ w ∈ U, ∀ c ≥ b, p c n w

theorem Controlled.both (hp : Controlled μ p) (hq : Controlled μ q) :
    Controlled μ (fun c n w => p c n w ∧ q c n w) := by
  intro σ hσ
  obtain ⟨a,ha,h⟩ := hp _ (half_pos hσ)
  obtain ⟨b,_,g⟩ := hq _ (half_pos hσ)
  refine ⟨max a b,ha.trans (le_max_left _ _),?_⟩
  intro n
  obtain ⟨U,hU,hu,hx⟩ := h n
  obtain ⟨V,hV,hv,hy⟩ := g n
  refine ⟨U ∩ V,hU.inter hV,?_,?_⟩
  · rw [compl_inter]
    exact (measureReal_union_le _ _).trans (by linarith)
  intro w hw c hc
  exact ⟨hx w hw.1 c ((le_max_left _ _).trans hc),
    hy w hw.2 c ((le_max_right _ _).trans hc)⟩

theorem Controlled.of_all (h : ∀ n w c, 1 ≤ c → p c n w) : Controlled μ p := by
  intro σ hσ
  exact ⟨1,le_rfl,fun n => ⟨univ,MeasurableSet.univ,by simpa using hσ.le,
    fun w _ => h n w⟩⟩

theorem Controlled.all {I : Type*} [Fintype I] {f : I → ℝ → ℕ → Ω → Prop}
    (h : ∀ i, Controlled μ (f i)) : Controlled μ (fun c n w => ∀ i, f i c n w) := by
  classical
  suffices ∀ S : Finset I, Controlled μ (fun c n w => ∀ i ∈ S, f i c n w) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact Controlled.of_all (by simp)
  | @insert i S _ ih => simpa using (h i).both ih

theorem Controlled.lift (hp : Controlled μ p)
    (h : ∀ b : ℝ, 1 ≤ b → ∃ a : ℝ, ∀ n w, p b n w → ∀ c ≥ a, q c n w) :
    Controlled μ q := by
  intro σ hσ
  obtain ⟨b,hb,hu⟩ := hp σ hσ
  obtain ⟨a,ha⟩ := h b hb
  refine ⟨max 1 a,le_max_left _ _,?_⟩
  intro n
  obtain ⟨U,hU,hm,hx⟩ := hu n
  exact ⟨U,hU,hm,fun w hw c hc =>
    ha n w (hx w hw b le_rfl) c ((le_max_right _ _).trans hc)⟩

theorem Controlled.likely (hp : Controlled μ p) {r : ℕ → Ω → Prop}
    (h : ∀ b : ℝ, 1 ≤ b → ∀ᶠ n in atTop, ∀ w, p b n w → r n w) :
    Likely μ r := by
  intro σ hσ
  obtain ⟨b,hb,hu⟩ := hp σ hσ
  filter_upwards [h b hb] with n hn
  obtain ⟨U,hU,hm,hx⟩ := hu n
  exact ⟨U,hU,hm,fun w hw => hn w (hx w hw b le_rfl)⟩

end Control

section Stationary

open MeasureTheory
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : ℝ → ℕ → Ω → Prop}
theorem Controlled.of_ae {r : ℕ → Ω → Prop} (h : ∀ n, ∀ᵐ w ∂μ, r n w) :
    Controlled μ (fun _ n w => r n w) := by
  intro σ hσ
  refine ⟨1,le_rfl,?_⟩
  intro n
  let B := {w | ¬r n w}
  refine ⟨(toMeasurable μ B)ᶜ,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · rw [compl_compl,measureReal_def,measure_toMeasurable,show μ B = 0 from ae_iff.mp (h n),
      ENNReal.toReal_zero]
    exact hσ.le
  intro w hw _ _
  by_contra hf
  exact hw (subset_toMeasurable μ B hf)

theorem Controlled.stationary [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {a : ℕ → Ω → Ω} (ha : ∀ n, MeasurePreserving (a n) μ μ) :
    Controlled μ (fun b n w => |f (a n w)| ≤ b) := by
  have hl : Likely μ (fun n w => |f w| ≤ (n:ℝ)) := by
    apply Likely.of_ae (fun n => measurableSet_le
      (continuous_abs.measurable.comp hf) measurable_const)
    exact ae_of_all _ fun w => tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop |f w|)
  intro σ hσ
  obtain ⟨k,U,hU,hu,h⟩ := (hl σ hσ).exists
  refine ⟨max 1 k,le_max_left _ _,?_⟩
  intro n
  refine ⟨a n ⁻¹' U,(ha n).measurable hU,?_,?_⟩
  · rw [← preimage_compl,(ha n).measureReal_preimage hU.compl.nullMeasurableSet]
    exact hu
  exact fun w hw c hc => (h _ hw).trans ((le_max_right _ _).trans hc)

end Stationary

end LocalTest.Masked.Typical
end
