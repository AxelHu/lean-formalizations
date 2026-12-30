import TestIndicators

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


open Real Resolution

/-- Proposition 2.4 with the Lipschitz criterion (10). The hypothesis counts
points lying on qualifying cells of any of the grids. Neither averaged tests
nor a terminal depth nor choices of tests at each point are inputs. -/
theorem regular_count {δ C β H τ : ℝ}
    (hd : 0 < δ) (hd' : δ < 1) (hc : 0 < C) (hb : 0 < β)
    (ht : 0 < τ) (hh : 0 < H) (l₀ : ℕ) :
    ∃ c > (0 : ℝ), ∀ {α ι : Type} [MeasurableSpace α] {μ : Measure α}
        {E : Set α} {s : Finset ι} {T : ι → Grid α}
        {N : ℕ} {A V : ℝ},
      s.Nonempty → MeasurableSet E →
      (∀ j ∈ s, (T j).Valid μ) →
      (∀ j ∈ s, E ⊆ (T j).root) →
      (∀ j ∈ s, μ.real (T j).root = V) →
      (∀ᵐ x ∂μ, x ∈ E → A ≤ ∑ j ∈ s, ∑ i ∈ Finset.range N,
        (T j).eligible μ E δ C β H τ l₀ i x) →
      μ.real E ≤ V * exp (-(c*A)/s.card) := by
  obtain ⟨hr,hf⟩ := Resolution.positive hc hb ht hh l₀
  obtain ⟨c,hc',main⟩ := measured_bound hd hd'
    (show 0 < 4 * factor C β H l₀ by positivity) hr
  refine ⟨c,hc',?_⟩
  intro α ι inst μ E s T N A V hs he hv ht' hv' hn
  exact main hs he hv ht' hv'
    (fun i hi => indicators (hv i hi) (ht' i hi) hc hb ht hh) hn

end Grid
end FlagRecovery.Density
