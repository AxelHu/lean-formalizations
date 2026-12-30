import ImageMoment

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

variable {ν : Measure α} {L θ R η : ℝ}

/-- After removing a small exceptional set for another measure, transfer
an exponential count bound by an upper power estimate. -/
theorem transfer_tail (he : E ⊆ F)
    {S : Set α} (hs : S ⊆ E) (ht : MeasurableSet S)
    (hl : 0 ≤ L) (hθ : 0 < θ) (hr : 0 ≤ R) (hv : 0 ≤ V)
    {c : ℝ} (hm : μ.real S ≤ V * exp (-(n*c)))
    (hx : ν.real (E \ S) ≤ R * exp (-(n*η)))
    (hu : ∀ D, D ⊆ F → MeasurableSet D → ν.real D ≤ L * (μ.real D)^θ) :
    ν.real E ≤ (L * V^θ + R) * exp (-(n*min (c*θ) η)) := by
  have hj := hu S (hs.trans he) ht
  have hp := rpow_le_rpow (measureReal_nonneg (μ:=μ) (s:=S)) hm hθ.le
  rw [mul_rpow hv (exp_pos _).le,← exp_mul] at hp
  have hq := hj.trans (mul_le_mul_of_nonneg_left hp hl)
  have hle : ν.real E ≤ ν.real S + ν.real (E \ S) := by
    have h := measureReal_union_le (μ:=ν) S (E \ S)
    have heq : S ∪ (E \ S) = E := by
      refine Set.Subset.antisymm (union_subset hs (fun _ h => h.1)) ?_
      intro x hx
      exact or_iff_not_imp_left.mpr (fun h' => ⟨hx,h'⟩)
    rwa [heq] at h
  rw [add_mul]
  refine hle.trans (add_le_add (hq.trans ?_) (hx.trans ?_))
  · rw [← mul_assoc,show -(n*c)*θ = -(n*(c*θ)) by ring]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (Nat.cast_nonneg _)))) (mul_nonneg hl (rpow_nonneg hv _))
  · exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (Nat.cast_nonneg _)))) hr

end Grid
end FlagRecovery.Density
