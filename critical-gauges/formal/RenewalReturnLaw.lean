import RenewalMerged

/-! The separator law and the distribution of actual return maps.
Finiteness follows from the finite mean duration. There is no
assumption that a map determines the duration of its spelling. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal

open Report

variable {A X Y : Type*}

theorem head_emit (w : List A) (z : List (List A)) : headRun (emit (w :: z)) = w := by
  induction w with
  | nil => rfl
  | cons i w ih => exact congrArg (List.cons i) ih

namespace Blocks

variable (d : Blocks A) (f : A → X → X) (b : X → Y) (c : Y → X)

theorem law_positive (u : List A) : 0 < d.law.real {u} := by
  rw [Measure.real,law_atom]
  exact ENNReal.toReal_pos (d.mass_pos u).ne' (d.mass_fin u)

abbrev returns := mergeLaw d.law (run f b c)

variable [Finite A]

theorem raw_finite : FiniteLetters d.raw := by
  let S := point (measurable_of_countable (fun x : Option A => [x]))
  have len : Integrable (fun x => ((S x).length : ℝ)) d.raw := by
    simpa only [S,point,List.length_cons,List.length_nil] using
      (integrable_const (μ := d.raw) ((0+1:ℕ) : ℝ))
  refine (finer (Y := identityReport _) (price S len).1
    (ae_of_all _ fun _ => ae_of_all _ fun _ h => ?_)).1
  exact (List.cons.inj h).1

/-- The spelling already has finite Shannon entropy before any merging. -/
theorem law_finite : FiniteLetters d.law := by
  let F := point (measurable_of_countable (emit (A := A)))
  have h := (price F (d.duration_real 1).1).1
  let e := cons_map d.law 0
  have a := (pull_cost e h).1
  let g : MeasurePreserving Prod.fst (d.law.prod (draw d.law 0)) d.law :=
    measurePreserving_fst
  apply (transfer g (identityReport _)).mp
  refine (finer (Y := (identityReport _).pull g.measurable) a
    (ae_of_all _ fun x => ae_of_all _ fun y h => ?_)).1
  change emit (y.1 :: y.2) = emit (x.1 :: x.2) at h
  simpa only [head_emit] using congrArg headRun h

theorem return_finite : FiniteLetters (d.returns f b c) :=
  merged_finite _ d.law_finite

theorem return_positive (s : Merged (run f b c)) : 0 < (d.returns f b c).real {s} :=
  merged_positive _ _ d.law_positive s

theorem return_atom (s : Merged (run f b c)) :
    (d.returns f b c).real {s} = d.law.real {u | run f b c u = s.act} :=
  merged_atom _ _ _

/-- The change of clock also holds at finite scales with an explicit error. -/
theorem return_clock (bij : ∀ u, Function.Bijective (run f b c u)) (n j : ℕ) :
    |positionBits d.raw (alphabet f b c) n - positionBits (d.returns f b c) Merged.act j| ≤
    3 + unitCost (Option A) * d.radius n j := by
  rw [returns,merged_position]
  exact d.clock f b c bij n j

theorem return_limit :
    Tendsto (fun j => positionBits (d.returns f b c) Merged.act j / j) atTop
      (𝓝 (rateBits (d.returns f b c) Merged.act)) :=
  rate_limit (d.return_finite f b c) _

theorem raw_limit (bij : ∀ u, Function.Bijective (run f b c u)) :
    Tendsto (fun n => positionBits d.raw (alphabet f b c) n / n) atTop
      (𝓝 (d.chance * rateBits (d.returns f b c) Merged.act)) := by
  rw [mul_comm]
  exact d.carry (d.return_clock f b c bij) (d.return_limit f b c)

theorem raw_identity (bij : ∀ u, Function.Bijective (run f b c u)) :
    rateBits d.raw (alphabet f b c) = d.chance * rateBits (d.returns f b c) Merged.act :=
  tendsto_nhds_unique (rate_limit d.raw_finite _) (d.raw_limit f b c bij)

theorem raw_le (bij : ∀ u, Function.Bijective (run f b c u)) :
    rateBits d.raw (alphabet f b c) ≤ d.chance * letterH (d.returns f b c) := by
  rw [d.raw_identity f b c bij]
  exact mul_le_mul_of_nonneg_left (rate_le (d.return_finite f b c) _) d.chance_pos.le

end Blocks
end Renewal
end
