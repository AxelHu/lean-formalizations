module
public import CantorModuli.Concave

/-!
# Maximum simultaneous prefix coverage

The parent population x is an actual integer. A choice at a vertex
assigns the src*x children arbitrarily to the dst target vertices.
Every allocation is admissible. No symmetry of the choices at different
vertices is imposed.
-/

@[expose] public section
namespace CantorModuli
open Finset

theorem Rule.mean_mono (d : Rule) {f g : ℕ → ℚ}
    (h : ∀ i < d.dst, f i ≤ g i) : d.mean f ≤ d.mean g := by
  apply div_le_div_of_nonneg_right _ d.pos.le
  exact sum_le_sum fun i hi => h i (mem_range.mp hi)

inductive Attains (reward : ℕ → ℚ) : List Rule → ℕ → ℚ → Prop where
  | last (x : ℕ) : Attains reward [] x (reward x)
  | next {rs : List Rule} {d : Rule} {x : ℕ} {count : ℕ → ℕ} {f : ℕ → ℚ}
    (total : ∑ i ∈ range d.dst, count i = d.src*x)
    (rest : ∀ i < d.dst, Attains reward rs (count i) (f i)) :
      Attains reward (d::rs) x (d.mean f)

def best (reward : ℕ → ℚ) : List Rule → ℕ → ℚ
  | [] => reward
  | d::rs => d.step (best reward rs)

theorem best_attained (reward : ℕ → ℚ) (rs : List Rule) (x : ℕ) :
    Attains reward rs x (best reward rs x) := by
  induction rs generalizing x with
  | nil => exact .last x
  | cons d rs ih =>
    exact .next (d.sum_split x) (f := fun i => best reward rs (d.split x i))
      (fun _ _ => ih _)

theorem best_concave {reward : ℕ → ℚ} (hf : Concave reward) (rs : List Rule) :
    Concave (best reward rs) := by
  induction rs with
  | nil => exact hf
  | cons d _ ih => exact d.preserves ih

theorem Attains.le_best {reward : ℕ → ℚ} {rs : List Rule} {x : ℕ} {u : ℚ}
    (h : Attains reward rs x u) (hf : Concave reward) : u ≤ best reward rs x := by
  induction h with
  | last => exact le_rfl
  | @next rs d x count f total _ ih =>
    exact (d.mean_mono ih).trans (d.maximal (best_concave hf rs) total)

/-- All terminal depths use exactly the same balanced splitting rule. -/
theorem optimal_coverage (rs : List Rule) (x : ℕ) :
    IsGreatest {v | Attains occupied rs x v} (best occupied rs x) :=
  ⟨best_attained _ _ _,fun _ h => Attains.le_best h occupied_concave⟩

theorem best_nonneg (rs : List Rule) (x : ℕ) : 0 ≤ best occupied rs x := by
  induction rs generalizing x with
  | nil => simp only [best,occupied]; split <;> simp
  | cons d _ ih =>
    exact div_nonneg (sum_nonneg (fun _ _ => ih _)) d.pos.le

theorem Rule.split_zero (d : Rule) (i : ℕ) : d.split 0 i = 0 := by
  simp [split,low,extra]

@[simp] theorem best_zero (rs : List Rule) : best occupied rs 0 = 0 := by
  induction rs with
  | nil => simp [best,occupied]
  | cons _ _ ih => simp [best,Rule.step,Rule.mean,Rule.split_zero,ih]

end CantorModuli
