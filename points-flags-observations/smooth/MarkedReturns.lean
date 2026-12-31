import TaggedLower

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

/-! A shift need only cost a bounded amount on each sample path.
The conclusion keeps the endpoint at the same physical time. -/

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R : ℕ → Set Ω} {z : ℕ → ℝ} {E : Set Ω} {T : Ω → Ω}
    {G : ℕ → Ω → ℝ}

def highScores (T : Ω → Ω) (G : ℕ → Ω → ℝ) (E : Set Ω) : Set Ω :=
  ⋂ k : ℕ, recurs (tagged T (fun n => {x | (k : ℝ) < G n x}) E)

omit [MeasurableSpace Ω] in
theorem score_iff {x : Ω} : x ∈ highScores T G E ↔
    ∀ k : ℕ, ∃ᶠ n in atTop, (k : ℝ) < G n x ∧ T^[n] x ∈ E := by
  simp only [highScores, recurs, tagged, mem_iInter, mem_setOf_eq, mem_inter_iff, mem_preimage]

omit [IsProbabilityMeasure μ] in
theorem score_invariant (hdrop : ∀ᵐ x ∂μ, ∃ c : ℝ, ∀ᶠ n in atTop,
    G (n+1) x ≤ G n (T x) + c) :
    highScores T G E ≤ᶠ[ae μ] T ⁻¹' highScores T G E := by
  filter_upwards [hdrop] with x hx
  change x ∈ highScores T G E → T x ∈ highScores T G E
  rw [score_iff, score_iff]
  obtain ⟨c,hc⟩ := hx
  obtain ⟨M,hM⟩ := eventually_atTop.mp hc
  intro hs k
  obtain ⟨l,hl⟩ := exists_nat_ge (k + c)
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hn,hh,hE⟩ := frequently_atTop.mp (hs l) (max M N + 1)
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨n, by omega, ?_, ?_⟩
    · have h := hM n (by omega)
      linarith
    · simpa only [Function.iterate_succ_apply] using hE

theorem marked_returns (hT : Ergodic T μ) (hG : ∀ n, Measurable (G n))
    (hdrop : ∀ᵐ x ∂μ, ∃ c : ℝ, ∀ᶠ n in atTop, G (n+1) x ≤ G n (T x) + c)
    (hA : ∀ n, MeasurableSet (A n)) (hR : ∀ n, MeasurableSet (R n))
    (hrev : ∀ n, (T^[n]) ⁻¹' R n = A n)
    (hpos : ∀ n, 0 ≤ z n) (hzero : Tendsto z atTop (𝓝 0))
    (hf : CountLimit μ z A) (hr : CountLimit μ z R)
    (hgap : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ x ∈ A n, (k : ℝ) < G n x)
    (hE : MeasurableSet E) (he : 0 < μ.real E) :
    ∀ᵐ x ∂μ, ∀ k : ℕ, ∃ᶠ n in atTop, (k : ℝ) < G n x ∧ T^[n] x ∈ E := by
  have hm : MeasurableSet (highScores T G E) :=
    MeasurableSet.iInter fun k => recurs_measurable
      (tagged_measurable hT.toMeasurePreserving.measurable
        (fun n => measurableSet_lt measurable_const (hG n)) hE)
  have hs : recurs (tagged T A E) ⊆ highScores T G E := by
    intro x hx
    change ∃ᶠ n in atTop, x ∈ tagged T A E n at hx
    apply score_iff.mpr
    intro k
    exact (hx.and_eventually (hgap k)).mono fun _ h => ⟨h.2 x h.1.1, h.1.2⟩
  have hp := lt_of_lt_of_le he ((tagged_lower hT.toMeasurePreserving hA hR hrev
    hpos hzero hf hr hE).trans (measureReal_mono hs))
  rcases hT.ae_empty_or_univ_of_ae_le_preimage hm.nullMeasurableSet (score_invariant hdrop)
    with h | h
  · rw [measureReal_congr h, measureReal_empty] at hp
    exact False.elim (lt_irrefl _ hp)
  · filter_upwards [h] with x hx
    exact score_iff.mp (hx.mpr (mem_univ x))

end FlagRecovery.Smooth
