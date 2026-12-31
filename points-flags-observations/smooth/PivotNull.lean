import RankWindow

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

/-! From forward and backward L¹ tests and conditional Taylor data
to nullity of an exceptional event.  The time and tail spaces can be
different.  All support, scale and approximation hypotheses are explicit. -/

variable {A Ω ν ι κ : Type} [TopologicalSpace A] [TopologicalSpace Ω]
    [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    [Fintype ν] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {s : Set A} {m : ℕ}
    {X : Type} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mX} {B E : Set X} {T : X → X}
    {F R : ℕ → Set X} {z : ℕ → ℝ} {G : ℕ → X → ℝ}

theorem pivot_null (hs : IsCompact s)
    (C : OpenChart ρ s (Fintype.card κ * (m + 1)) (ν ⊕ Lower ι))
    (hT : Ergodic T μ) (hG : ∀ n, Measurable (G n))
    (hdrop : ∀ᵐ x ∂μ, ∃ c : ℝ, ∀ᶠ n in atTop, G (n+1) x ≤ G n (T x) + c)
    (hF : ∀ n, MeasurableSet (F n)) (hR : ∀ n, MeasurableSet (R n))
    (hrev : ∀ n, (T^[n]) ⁻¹' R n = F n)
    (hpos : ∀ n, 0 ≤ z n) (hzero : Tendsto z atTop (𝓝 0))
    (hf : Tendsto (fun N => ∫ x, ‖hits F z N x - 1‖ ∂μ) atTop (𝓝 0))
    (hr : Tendsto (fun N => ∫ x, ‖hits R z N x - 1‖ ∂μ) atTop (𝓝 0))
    (hgap : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ x ∈ F n, (k : ℝ) < G n x)
    (hE : MeasurableSet E) (he : 0 < μ.real E)
    (hB : MeasurableSet[⨆ n, ℱ n] B)
    (hw : ∀ K : ℝ, 1 ≤ K → ∀ᵐ x ∂μ, x ∈ B →
      ∃ L b : ℝ, K ≤ L ∧ 0 < b ∧ ∀ᶠ n in atTop, 0 < G n x → T^[n] x ∈ E →
        RankWindow κ m C K L b (G n x) (1 - posterior μ ℱ B n x)) :
    μ B = 0 := by
  have hm := marked_returns hT hG hdrop hF hR hrev hpos hzero
    (countLimit_of_L1 hF hf) (countLimit_of_L1 hR hr) hgap hE he
  obtain ⟨K,hK,δ,hd,h⟩ := rank_window_loss hs C
  apply zero_of_marked_losses hd hB hm
  filter_upwards [hw K hK] with x hx hxB
  obtain ⟨L,b,hL,hb,ha⟩ := hx hxB
  obtain ⟨k,hk⟩ := h L b hL hb
  refine ⟨k,?_⟩
  filter_upwards [ha] with n hn hg ht
  exact hk _ _ hg (hn ((Nat.cast_nonneg k).trans_lt hg) ht)

end FlagRecovery.Smooth
