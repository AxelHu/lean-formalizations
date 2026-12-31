import ReturnCounts

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

/-! A two-sided count gives a lower bound for a recurrence probability.
No regularity of the terminal event, or independence of the test and
terminal events, is required. -/

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R : ℕ → Set Ω} {z : ℕ → ℝ} {E : Set Ω} {T : Ω → Ω}

def tagged (T : Ω → Ω) (A : ℕ → Set Ω) (E : Set Ω) (n : ℕ) : Set Ω :=
  A n ∩ (T^[n]) ⁻¹' E

theorem tagged_measurable (hT : Measurable T) (hA : ∀ n, MeasurableSet (A n))
    (hE : MeasurableSet E) (n : ℕ) : MeasurableSet (tagged T A E n) :=
  (hA n).inter (hE.preimage (hT.iterate _))

theorem tagged_lower (hT : MeasurePreserving T μ μ)
    (hA : ∀ n, MeasurableSet (A n)) (hR : ∀ n, MeasurableSet (R n))
    (hrev : ∀ n, (T^[n]) ⁻¹' R n = A n)
    (hpos : ∀ n, 0 ≤ z n) (hzero : Tendsto z atTop (𝓝 0))
    (hf : CountLimit μ z A) (hr : CountLimit μ z R)
    (hE : MeasurableSet E) :
    μ.real E ≤ μ.real (recurs (tagged T A E)) := by
  let B := tailsOf (tagged T A E)
  have hB := tails_measurable (tagged_measurable hT.measurable hA hE)
  have hlim (N : ℕ) : μ.real E ≤ μ.real (B N) := by
    have hl : Tendsto (fun M => z M * (N : ℝ) + densitySum μ A z (B N) M)
        atTop (𝓝 (μ.real (B N))) := by
      simpa using (hzero.mul_const (N : ℝ)).add (hf (B N) (hB N))
    apply le_of_tendsto_of_tendsto' (hr E hE) hl
    intro M
    unfold densitySum
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hpos _)
    have hcard : (∑ n ∈ Finset.range M, if n < N then (1 : ℝ) else 0) ≤ N := by
      rw [Finset.sum_boole]
      have hsub : ((Finset.range M).filter (· < N)) ⊆ Finset.range N := by
        intro n hn
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range N)
    refine le_trans ?_ (add_le_add hcard (le_refl _))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n _
    by_cases hn : n < N
    · rw [if_pos hn]
      exact measureReal_le_one.trans (le_add_of_nonneg_right measureReal_nonneg)
    rw [if_neg hn, zero_add, ← (hT.iterate n).measureReal_preimage
      (hE.inter (hR n)).nullMeasurableSet, preimage_inter, hrev]
    refine measureReal_mono ?_
    intro x hx
    exact ⟨mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_of_not_gt hn, hx.2, hx.1⟩⟩, hx.2⟩
  have hd : Antitone B := by
    intro i j hij x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨hjn,h⟩ := mem_iUnion.mp hn
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨hij.trans hjn,h⟩⟩
  rw [recurs_eq]
  exact ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (hB n).nullMeasurableSet)
        hd ⟨0,measure_ne_top μ _⟩)) hlim

end FlagRecovery.Smooth
