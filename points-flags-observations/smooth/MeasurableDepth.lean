import CoverLower
import FirstDifference

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

variable {X : Type} [MeasurableSpace X]

theorem cut_measurable {W : X → Depth}
    (h : ∀ n, Measurable fun x => (W x).w n) (m : ℕ) :
    Measurable fun x => (W x).cut m := by
  apply measurable_to_countable'
  intro n
  have H : (fun x => (W x).cut m) ⁻¹' {n} =
      {x | (m : ℝ) ≤ (W x).w n} ∩ ⋂ k < n, {x | (W x).w k < m} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_setOf_eq]
    constructor
    · rintro rfl
      exact ⟨(W x).hit _,fun _ h₁ => (W x).miss h₁⟩
    · rintro ⟨h₀,h₁⟩
      exact le_antisymm (le_of_not_gt (fun hn => ((W x).miss hn).not_ge h₀))
        (le_of_not_gt (fun hn => (h₁ _ hn).not_ge ((W x).hit _)))
  rw [H]
  exact (measurableSet_le measurable_const (h _)).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt (h k) measurable_const)

theorem target_measurable {W : X → Depth} (d b : ℝ)
    (h : ∀ n, Measurable fun x => (W x).w n) (m : ℕ) :
    Measurable fun x => (W x).target d b m := by
  have hc : Measurable (fun k : ℕ => (k : ℝ)) := measurable_of_countable _
  exact measurable_const.add (measurable_const.mul (hc.comp (cut_measurable h m)))

namespace Schedule
open scoped Classical
variable {γ : ℝ} {f g : ℕ → X → ℝ}

def randomPath (hg : 1 ≤ γ) (f g : ℕ → X → ℝ) (x : X) :=
  path hg (fun n => f n x) (fun n => g n x)

theorem path_measurable (hg : 1 ≤ γ)
    (hf : ∀ n, Measurable (f n)) (hh : ∀ n, Measurable (g n)) (k : ℕ) :
    Measurable fun x => (randomPath hg f g x).w k := by
  have hd (n : ℕ) :
      Measurable fun x => choice (fun i => f i x) (fun i => g i x) n := by
    by_cases h : first n
    · simpa only [choice, if_pos h] using hf n
    simpa only [choice, if_neg h] using hh n
  induction k with
  | zero =>
    simp only [Depth.initial]
    exact measurable_const
  | succ k ih =>
    change Measurable (fun x => ∑ j ∈ Finset.range (k+1),
      rise γ (fun i => f i x) (fun i => g i x) j)
    simp only [Finset.sum_range_succ]
    apply ih.add
    exact measurable_const.div (measurable_const.max (measurable_const.min (hd k)))

end Schedule
end FlagRecovery.Smooth
