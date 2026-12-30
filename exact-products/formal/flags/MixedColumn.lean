import RelativeCosts
import Propagation

/-!
A prefix in column zero and a disjoint linear configuration.
The suffix argument only applies to the first component.
-/

noncomputable section
namespace FlagRecovery.Price.Family
open Finset Posterior
variable {ι : Type*} [DecidableEq ι] (F : Family ι)
  {C A D : Finset ι}

theorem prefix_mixed (rem : F.Removable)
    (ac : F.admissible C) (aa : F.admissible A) (ad : F.admissible D)
    (sub : A ⊆ C) (out : Disjoint D C) (suffix : F.SuffixAt A C) :
    F.info (A ∪ D) = min (F.info (C ∪ D)) (cost F.w A + F.info D) := by
  have au := F.union aa ad
  have al := F.union ac ad
  have first := F.mono au al (union_subset_union sub (Subset.refl _))
  have apart := Disjoint.mono_left sub out.symm
  have second := F.increment ad au subset_union_right
  have e : (A ∪ D) \ D = A := by
    ext i
    simp only [mem_sdiff, mem_union]
    have away : i ∈ A → i ∉ D := avoid apart
    tauto
  rw [e, add_comm] at second
  apply le_antisymm (le_min first second)
  obtain ⟨P, pc, po, uc, same, paid⟩ := F.union_closed rem au
  by_cases dis : Disjoint A P
  · have ds : Disjoint A (D \ P) := Disjoint.mono_right sdiff_subset apart
    have cut : (A ∪ D) \ P = A ∪ (D \ P) := by
      ext i
      have away : i ∈ A → i ∉ P := avoid dis
      simp only [mem_sdiff, mem_union]
      tauto
    rw [cut, cost, sum_union ds] at paid
    have ap := F.closed_adm pc
    have both := F.union ad ap
    have u := F.increment ap both subset_union_right
    have eq : (D ∪ P) \ P = D \ P := by
      ext i
      simp only [mem_sdiff,mem_union]
      tauto
    rw [eq] at u
    refine (min_le_right _ _).trans ?_
    unfold cost at *
    linarith only [F.mono ad both subset_union_left, u, paid]
  · have cover := suffix P pc po dis
    have more : C ∪ D ⊆ A ∪ D ∪ P := by
      intro i hi
      simp only [mem_union] at hi ⊢
      have imp : i ∈ C → i ∈ A ∨ i ∈ P := fun h => mem_union.mp (cover h)
      tauto
    exact (min_le_left _ _).trans ((F.mono al (F.closed_adm uc) more).trans_eq same)

variable {T R Z B : Type*} [MeasurableSpace T] [MeasurableSpace R] [MeasurableSpace B]

/-- At the capacity endpoint, excluding a proper cut forces closedness.
There is no assertion of closedness when the base already determines
the full flag. -/
theorem closed_endpoint (ac : F.admissible C) (out : F.Outside C)
    (strict : F.info C < F.info F.roots)
    (cut : ∀ J, C ⊂ J → J ≠ F.roots → F.closed J → F.ordinary J →
        F.info J = F.info C → CutExperiment B T R Z) : F.closed C := by
  obtain ⟨J, jc, sub, eq⟩ := F.extend ac
  have ord : F.ordinary J := by
    by_contra h
    obtain ⟨i, ij, ic, adm, gain⟩ := out J jc sub h
    have smaller : C ⊆ J.erase i := by
      intro a ha
      exact mem_erase.mpr ⟨fun ai => ic (ai ▸ ha), sub ha⟩
    have pos := F.positive i (F.within (F.closed_adm jc) ij)
    linarith only [F.mono ac adm smaller, pos, gain, eq]
  by_cases back : J ⊆ C
  · exact (Subset.antisymm back sub) ▸ jc
  have ne : J ≠ F.roots := fun e => (ne_of_lt strict) (eq.symm.trans (congrArg F.info e))
  exact (incompatible (cut J ⟨sub, back⟩ ne jc ord eq)).elim

/-- At full column depth the second budget is redundant since the
total budget is already bounded by the base cost plus linear entropy. -/
theorem whole_mixed (ac : F.admissible C) (ad : F.admissible D)
    (out : F.Outside C) (dis : Disjoint D C)
    (paid : F.info C = min (cost F.w C) (F.info F.roots))
    (cut : F.info C = cost F.w C → ∀ J, C ⊂ J → J ≠ F.roots →
        F.closed J → F.ordinary J → F.info J = F.info C → CutExperiment B T R Z)
    (test : ∀ cl : F.closed C, ∃ g, (F.relative cl).HasPair g ∧
      (F.relative cl).Directions g) :
    F.info (C ∪ D) = min (F.info F.roots) (cost F.w C + cost F.w D) := by
  have au := F.union ac ad
  have nn : 0 ≤ cost F.w D := sum_nonneg fun i hi => (F.positive i (F.within ad hi)).le
  rcases lt_or_ge (F.info C) (F.info F.roots) with strict|sat
  · have full : F.info C = cost F.w C := by
      rcases min_choice (cost F.w C) (F.info F.roots) with a|b
      · exact paid.trans a
      exact ((ne_of_lt strict) (paid.trans b)).elim
    have cl := F.closed_endpoint ac out strict (cut full)
    obtain ⟨g,pairs,dirs⟩ := test cl
    rw [F.relative_cost cl out pairs dirs ad dis, ← min_add_add_left]
    rw [add_sub_cancel, full]
  · have low := F.mono ac au subset_union_left
    have high := F.mono au F.top (F.within au)
    rw [min_eq_left (by linarith only [sat, F.cap ac, nn])]
    linarith only [low,high,sat]

theorem mixed (rem : F.Removable)
    (ac : F.admissible C) (aa : F.admissible A) (ad : F.admissible D)
    (sub : A ⊆ C) (dis : Disjoint D C) (suffix : F.SuffixAt A C)
    (out : F.Outside C)
    (paid : F.info C = min (cost F.w C) (F.info F.roots))
    (cut : F.info C = cost F.w C → ∀ J, C ⊂ J → J ≠ F.roots →
        F.closed J → F.ordinary J → F.info J = F.info C → CutExperiment B T R Z)
    (test : ∀ cl : F.closed C, ∃ g, (F.relative cl).HasPair g ∧
      (F.relative cl).Directions g)
    (b : ℝ) (linear : F.info D = min b (cost F.w D)) :
    F.info (A ∪ D) = min (F.info F.roots) (cost F.w A + min b (cost F.w D)) := by
  have le := cost_mono sub (w := F.w) (fun i hi => (F.positive i (F.within ac hi)).le)
  rw [F.prefix_mixed rem ac aa ad sub dis suffix,
    F.whole_mixed ac ad out dis paid cut test, min_assoc, ← linear,
    min_eq_right (add_le_add le (F.cap ad))]

end FlagRecovery.Price.Family
