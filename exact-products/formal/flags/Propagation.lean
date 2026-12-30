import FirstCut
import FibreEvent
import CutTube

/-!
Conditional proof of affine recovery. The remaining inputs are
the analytic construction of the two experiments for a missing cut,
the two-resolution estimates on a closed column and the deletion
properties for configurations. No fibrewise entropy or positive-mass
assumption after conditioning on the grid is made.
-/

noncomputable section
namespace FlagRecovery
open Real MeasureTheory Set InformationTheory Filter ProbabilityTheory
open scoped Topology ENNReal

namespace Posterior
variable {T R Z B : Type*} [MeasurableSpace T] [MeasurableSpace R] [MeasurableSpace B]

/-- B indexes the first prefix, reference and known tail coordinates,
T the first tail, R the rival prefix. The set 'good' can be chosen
after fixing b, but it must work for all rivals simultaneously. -/
def TwoLines (Q : Measure (B × T × R)) (E : Set (B × T × R))
    (Z : Type*) (N : ℕ) (p : ℝ≥0∞) : Prop :=
  ∃ (β : Measure B) (_ : IsProbabilityMeasure β)
    (κ : Kernel B (T × R)) (_ : IsMarkovKernel κ),
    Q = β.compProd κ ∧ MeasurableSet E ∧
    ∀ᵐ b ∂β, ∃ (ν : Measure T) (_ : IsFiniteMeasure ν)
      (q : Z → Measure R) (_ : ∀ z, IsProbabilityMeasure (q z))
      (s : Finset Z) (c : T → Z), s.card ≤ N ∧
      (κ b) (Prod.mk b ⁻¹' E) = (∫⁻ x, q (c x) ((fun y => (b,x,y)) ⁻¹' E) ∂ν) ∧
      (∀ x y, (b,x,y) ∈ E → c x ∈ s) ∧
      ∃ (good : Set T) (X : T → ℝ) (radius : ℝ),
        (∀ y, ν {x | x ∈ good ∧ |X x - y| ≤ radius} ≤ p) ∧
        ∀ r : R, Crossed (Prod.mk b ⁻¹' E) good X r radius

theorem fibre_cover {Q : Measure (B × T × R)} {E : Set (B × T × R)}
    {N : ℕ} {p : ℝ≥0∞} (h : TwoLines Q E Z N p) :
    Covered Q E Z N p := by
  obtain ⟨β, hb, κ, hk, eq, hm, h⟩ := h
  refine ⟨β, hb, κ, hk, eq, hm, ?_⟩
  filter_upwards [h] with b h
  obtain ⟨ν, hn, q, hq, s, c, ns, eq, live, good, X, r, esc, tube⟩ := h
  exact ⟨ν, hn, q, hq, s, c, ns, eq, live, frozen_crossing ν esc tube⟩

def CutExperiment (B T R Z : Type*) [MeasurableSpace T]
    [MeasurableSpace R] [MeasurableSpace B] : Prop :=
  ∃ (P Q : ℕ → Measure (B × T × R))
    (_ : ∀ n, IsFiniteMeasure (P n)) (_ : ∀ n, IsFiniteMeasure (Q n))
    (E : ℕ → Set (B × T × R)) (N : ℕ → ℕ) (a b : ℝ),
    0 < a ∧ 0 < b ∧
    (∀ᶠ n in atTop, klDiv (P n) (Q n) ≠ ∞) ∧
    Tendsto (fun n : ℕ => (klDiv (P n) (Q n)).toReal / (n:ℝ)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, (N n : ℝ) ≤ exp (a * n)) ∧
    (∀ᶠ n in atTop, TwoLines (Q n) (E n) Z (N n) (ENNReal.ofReal (exp (-(2 * a * n))))) ∧
    (∃ᶠ n in atTop, b ≤ (P n).real (E n))

theorem incompatible : ¬ CutExperiment B T R Z := by
  rintro ⟨P, Q, hp, hq, E, N, a, b, ap, bp, finite, small, cost, lines, freq⟩
  have lim := covered_vanish ap finite small cost (lines.mono fun _ h => fibre_cover h)
  obtain ⟨_, low, high⟩ := (freq.and_eventually (lim.eventually (gt_mem_nhds bp))).exists
  exact (not_le.mpr high) low

end Posterior

namespace Price.Family
open Finset Posterior
variable {ι : Type*} [DecidableEq ι] (F : Family ι) (C : Finset ι)
variable {T R Z B : Type*} [MeasurableSpace T] [MeasurableSpace R] [MeasurableSpace B]

/-- With less information than column capacity the full augmented
observation has the same information as the column. -/
theorem recovery (remove : F.Removable) (ac : F.admissible C)
    (zero : F.info ∅ = 0) (sp : 0 < F.info C)
    (different : ∃ a ∈ C, ∃ z ∈ C, F.w a < F.w z)
    (tests : F.ColumnTests C) (outside : F.Outside C)
    {D : Finset ι} (ad : F.admissible D) (suffix : F.SuffixAt D C)
    (strict : cost F.w D < F.info C)
    (geometry : ∀ J, C ⊂ J → J ≠ F.roots → F.closed J → F.ordinary J →
      F.info J = F.info C → F.closed D → CutExperiment B T R Z)
    (loss : F.info C < cost F.w C) :
    F.closed F.roots ∧ F.info F.roots = F.info C := by
  obtain ⟨J, cj, cl, ordinary, eq⟩ := F.first_cut C ac sp different tests outside loss
  have less := (F.cap ad).trans_lt strict
  have cd := (F.prefix_closed remove ad ac suffix zero less).1
  by_cases h : J = F.roots
  · exact h ▸ (show F.closed J ∧ F.info J = F.info C from ⟨cl, eq⟩)
  exact (incompatible (geometry J cj h cl ordinary eq cd)).elim

theorem affine_budget (remove : F.Removable) (ac : F.admissible C)
    (zero : F.info ∅ = 0) (sp : 0 < F.info C)
    (different : ∃ a ∈ C, ∃ z ∈ C, F.w a < F.w z)
    (tests : F.ColumnTests C) (outside : F.Outside C)
    (cut : F.info C < cost F.w C → ∃ D, F.admissible D ∧ F.SuffixAt D C ∧
      cost F.w D < F.info C ∧
      ∀ J, C ⊂ J → J ≠ F.roots → F.closed J → F.ordinary J →
        F.info J = F.info C → F.closed D → CutExperiment B T R Z) :
    F.info C = min (cost F.w C) (F.info F.roots) := by
  refine le_antisymm (le_min (F.cap ac) (F.mono ac F.top (F.within ac))) ?_
  by_cases loss : F.info C < cost F.w C
  · obtain ⟨D, ad, suffix, strict, geom⟩ := cut loss
    have eq := (F.recovery C remove ac zero sp different tests outside ad suffix strict geom loss).2
    exact (min_le_right _ _).trans_eq eq
  exact (min_le_left _ _).trans (le_of_not_gt loss)

end Price.Family
end FlagRecovery
