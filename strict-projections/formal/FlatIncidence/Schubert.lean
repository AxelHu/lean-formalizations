import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact strict and closed thresholds, the optimal incidence type, and its parameter count. -/

noncomputable section

namespace FlatIncidence

namespace Schubert

/-- A witness plane of dimension a+j has image rank j and kernel dimension a. -/
def score (s : ℝ) (a j : ℕ) : ℝ :=
  max 0 (s - ((a + j : ℕ) : ℝ)) + j

theorem score_eq (s : ℝ) (a j : ℕ) :
    score s a j = max (j : ℝ) (s - a) := by
  unfold score
  rw [← max_add_add_right, zero_add, Nat.cast_add]
  congr 1
  ring

/-- The lower cover constraint precisely factors into two integer conditions. -/
theorem strict_iff {s u : ℝ} (hus : u ≤ s) (a j : ℕ) :
    score s a j < u ↔ ⌊s-u⌋₊ + 1 ≤ a ∧ j < ⌈u⌉₊ := by
  rw [score_eq, max_lt_iff, Nat.lt_ceil, Nat.succ_le_iff,
    Nat.floor_lt (sub_nonneg.mpr hus)]
  exact and_comm.trans (and_congr_left' (by constructor <;> intro <;> linarith))

theorem closed_iff {s u : ℝ} (hu : 0 ≤ u) (a j : ℕ) :
    score s a j ≤ u ↔ ⌈s-u⌉₊ ≤ a ∧ j ≤ ⌊u⌋₊ := by
  rw [score_eq, max_le_iff, Nat.ceil_le, Nat.le_floor_iff hu]
  exact and_comm.trans (and_congr_left' (by constructor <;> intro <;> linarith))

def feasible (d k a j : ℕ) : Prop := a ≤ d-k ∧ j ≤ k

def codim (k a j : ℕ) := a * (k-j)

theorem monotone {p q k a j : ℕ} (hp : p ≤ a) (hq : j ≤ q) :
    codim k p q ≤ codim k a j :=
  Nat.mul_le_mul hp (Nat.sub_le_sub_left hq k)

/-- The minimum codimension and the attaining pair for a strict threshold.
If the required kernel dimension is too large there is no witness. -/
theorem strict_optimum {d k : ℕ} {s u : ℝ} (hu : 0 < u) (hus : u ≤ s)
    (huk : u ≤ (k : ℝ)) :
    let p := ⌊s-u⌋₊ + 1
    let j := ⌈u⌉₊ - 1
    (∀ a b, feasible d k a b → score s a b < u →
      p ≤ d-k ∧ codim k p j ≤ codim k a b) ∧
    (p ≤ d-k → feasible d k p j ∧ score s p j < u ∧ s < (p+j : ℕ) + (1:ℝ)) := by
  have ck := Nat.ceil_le.mpr huk
  have cu : 0 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by simpa using hu)
  intro p j
  constructor
  · intro a b hab h
    obtain ⟨ha, hb⟩ := (strict_iff hus a b).mp h
    exact ⟨ha.trans hab.1, monotone ha (by dsimp [j]; omega)⟩
  · intro h
    have jt : j < ⌈u⌉₊ := by dsimp [j]; omega
    refine ⟨⟨h, jt.le.trans ck⟩, (strict_iff hus p j).mpr ⟨le_rfl, jt⟩, ?_⟩
    have hp : s-u < (p : ℝ) := by
      dsimp [p]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    have hj : (⌈u⌉₊ : ℝ) = (j : ℝ) + 1 := by
      exact_mod_cast (show ⌈u⌉₊ = j + 1 by dsimp [j]; omega)
    rw [Nat.cast_add]
    linarith [Nat.le_ceil u]

theorem closed_optimum {d k : ℕ} {s u : ℝ} (hu : 0 ≤ u)
    (huk : u ≤ (k : ℝ)) :
    let p := ⌈s-u⌉₊
    let j := ⌊u⌋₊
    (∀ a b, feasible d k a b → score s a b ≤ u →
      p ≤ d-k ∧ codim k p j ≤ codim k a b) ∧
    (p ≤ d-k → feasible d k p j ∧ score s p j ≤ u ∧ s < (p+j : ℕ) + (1:ℝ)) := by
  intro p j
  constructor
  · intro a b hab h
    obtain ⟨ha,hb⟩ := (closed_iff hu a b).mp h
    exact ⟨ha.trans hab.1, monotone ha hb⟩
  · intro h
    refine ⟨⟨h, Nat.floor_le_of_le huk⟩, (closed_iff hu p j).mpr ⟨le_rfl, le_rfl⟩, ?_⟩
    rw [Nat.cast_add]
    dsimp [p,j]
    linarith [Nat.le_ceil (s-u), Nat.lt_floor_add_one u]

/-- Count dimensions in the graph coordinates for the whole rank stratum. -/
theorem stratum (d k a j : ℤ) :
    a*j + (d-k-a)*(d-(a+j)-(d-k-a)) + (d-k-a)*j =
    k*(d-k) - a*(k-j) := by ring

end Schubert

end FlatIncidence
