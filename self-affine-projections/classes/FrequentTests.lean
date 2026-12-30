import RegularCount
import InverseMoment

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


open Resolution Real Layers

variable {ι : Type} {s : Finset ι} {T : ι → Grid α} {F : Set α}
    {g : α → ℝ} {V δ C β H τ B K a : ℝ} {l₀ : ℕ}

/-- A single family of grids and tests used at all thresholds. -/
structure Cover (μ : Measure α) (F : Set α) (s : Finset ι) (T : ι → Grid α)
    (V : ℝ) : Prop where
  used : s.Nonempty
  valid : ∀ j ∈ s, (T j).Valid μ
  base : ∀ j ∈ s, F ⊆ (T j).root
  size : ∀ j ∈ s, μ.real (T j).root = V

theorem Cover.size_pos (h : Cover μ F s T V) : 0 < V := by
  obtain ⟨i,hi⟩ := h.used
  exact ((h.valid i hi).pos 0 _ (T i).full).trans_eq (h.size i hi)

theorem Cover.finite (h : Cover μ F s T V) : μ F ≠ ⊤ := by
  obtain ⟨i,hi⟩ := h.used
  exact measure_ne_top_of_subset (h.base i hi) (h.valid i hi).finite

theorem Cover.volume (h : Cover μ F s T V) : μ.real F ≤ V := by
  obtain ⟨i,hi⟩ := h.used
  exact (measureReal_mono (h.base i hi) (h.valid i hi).finite).trans_eq (h.size i hi)

def frequent (μ : Measure α) (E : Set α) (s : Finset ι) (T : ι → Grid α)
    (δ C β H τ : ℝ) (l₀ : ℕ) (A : ℝ) : Prop :=
  ∃ N : ℕ, ∀ᵐ x ∂μ, x ∈ E → A ≤ ∑ j ∈ s, ∑ i ∈ Finset.range N,
      (T j).eligible μ E δ C β H τ l₀ i x

theorem exp_marks (hd : 0 < δ) (hd' : δ < 1) (hc : 0 < C) (hb : 0 < β)
    (ht : 0 < τ) (hh : 0 < H) (l₀ : ℕ) (s : Finset ι) (hs : s.Nonempty) :
    ∃ c > (0 : ℝ), ∀ {α : Type} [MeasurableSpace α] {μ : Measure α}
        {F E : Set α} {T : ι → Grid α} {A V : ℝ},
      Cover μ F s T V → E ⊆ F → MeasurableSet E →
      frequent μ E s T δ C β H τ l₀ A →
      μ.real E ≤ V * exp (-A*c) := by
  obtain ⟨c,hc',main⟩ := regular_count hd hd' hc hb ht hh l₀
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  refine ⟨c / s.card,by positivity,?_⟩
  intro α inst μ F E T A V h he hm ht'
  obtain ⟨N,hn⟩ := ht'
  have he' (j : ι) (hj : j ∈ s) : E ⊆ (T j).root := he.trans (h.base j hj)
  have hw := main hs hm h.valid he' h.size hn
  rwa [show -A * (c / s.card) = -(c * A) / s.card by ring]

end Grid
end FlagRecovery.Density
