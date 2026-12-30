import OptimizeSplit
import ThresholdSplit

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

namespace Comparison

open Real Set

variable {α : Type} [MeasurableSpace α] {μ ν : Measure α} {g : α → ℝ} {F A : Set α}
    {M b a L t : ℝ}

/-- A quantitative absolute continuity estimate. A is a Borel subset
of the common observation region. The numerator is the other law ν
and the denominator is the law with density g relative to μ. -/
theorem power (hf : μ F ≠ ⊤) (hf' : ν F ≠ ⊤) (h0 : ∀ x, 0 ≤ g x)
    (hg : Measurable g) (hi : IntegrableOn g F μ)
    (hp : ∀ᵐ x ∂ν, x ∈ F → 0 < g x)
    (hj : IntegrableOn (fun x => g x ^ (-b)) F ν)
    (hv : (∫ x in F, g x ^ (-b) ∂ν) ≤ M)
    (ha : 0 < a) (hb : 0 < b) (hl : 0 ≤ L)
    (hu : ∀ D, D ⊆ F → MeasurableSet D → ν.real D ≤ L * (μ.real D)^a)
    (he : A ⊆ F) (hm : MeasurableSet A) :
    ν.real A ≤ (M + L) * (∫ x in A, g x ∂μ) ^ (a*b/(a+b)) := by
  apply optimize (integral_nonneg h0) ha hb hl
  intro t ht
  let S := {x ∈ A | g x < t}
  let B := {x ∈ A | t ≤ g x}
  have hs : S ⊆ A := fun _ h => h.1
  have hd : B ⊆ A := fun _ h => h.1
  have hx : MeasurableSet S := hm.inter (measurableSet_lt hg measurable_const)
  have hy : MeasurableSet B := hm.inter (measurableSet_le measurable_const hg)
  have hs' := small_values hf' h0 hp hj hv hb (hs.trans he) hx (fun _ h => h.2) ht
  have hd' := large_values hf h0 hi he hd hy (fun _ h => h.2) ht
  have hB := (hu B (hd.trans he) hy).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow measureReal_nonneg hd' ha.le) hl)
  have heq : S ∪ B = A := by
    refine Set.Subset.antisymm (union_subset hs hd) ?_
    intro x hx
    rcases lt_or_ge (g x) t with h|h
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hx,h⟩
  exact (show ν.real A ≤ ν.real S + ν.real B by
    simpa only [heq] using measureReal_union_le (μ:=ν) S B).trans (add_le_add hs' hB)

end Comparison
end FlagRecovery.Density
