import MeasuredCount
import RegularTest

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


open Real Resolution

variable {N : ℕ} {δ C β H τ : ℝ} {l₀ : ℕ}

/-- Indicator of the cells admitting a regular test. It is defined by
existence, without making a choice of an address above each observed value. -/
def eligible (G : Grid α) (μ : Measure α) (E : Set α)
    (δ C β H τ : ℝ) (l₀ n : ℕ) (x : α) : ℝ :=
  if ∃ R ∈ G.levels n, x ∈ R ∧ Nonempty (G.Regular μ E n R δ C β H τ l₀)
  then 1 else 0

theorem eligible_on (hQ : Q ∈ G.levels n) {x : α} (hx : x ∈ Q) :
    G.eligible μ E δ C β H τ l₀ n x =
    if Nonempty (G.Regular μ E n Q δ C β H τ l₀) then 1 else 0 := by
  unfold eligible
  have hi : (∃ R ∈ G.levels n, x ∈ R ∧ Nonempty (G.Regular μ E n R δ C β H τ l₀)) ↔
      Nonempty (G.Regular μ E n Q δ C β H τ l₀) := by
    refine ⟨?_, fun h => ⟨Q,hQ,hx,h⟩⟩
    rintro ⟨R,hr,hx',h⟩
    rwa [← equal hr hQ hx' hx]
  simp only [hi]

theorem flat_eligible : G.flat n (G.eligible μ E δ C β H τ l₀ n) := by
  intro R hr x hx y hy
  rw [eligible_on hr hx,eligible_on hr hy]

theorem indicators (h : G.Valid μ) (he : E ⊆ G.root)
    (hc : 0 < C) (hb : 0 < β) (ht : 0 < τ) (hh : 0 < H) :
    G.Marking μ E N δ (4 * factor C β H l₀) (rate C β τ)
      (G.eligible μ E δ C β H τ l₀) where
  scale _ _ := flat_eligible
  upper _ _ _ _ := by unfold eligible; split <;> simp
  integrable i _ := ((flat_eligible (n:=i)).integrable h G.full (Nat.zero_le i)).mono_set he
  local_test := by
    intro i _ R hr x hx hp _
    rw [eligible_on hr hx] at hp
    split at hp
    next hw =>
      obtain ⟨W⟩ := hw
      exact ⟨W.witness h hr hc hb ht hh⟩
    next => exact (lt_irrefl _ hp).elim

end Grid
end FlagRecovery.Density
