module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Three cyclic scans of a ternary tree
The lists are traversals of the very same leaves.  Counts may be repeated.
-/

@[expose] public section
namespace WeightBlocks
noncomputable section

-- No compiled constructor-tag accessor is used in the proof modules.
set_option genCtorIdx false in
inductive Triad : ℕ → Type
  | leaf (a : ℕ) : Triad 0
  | fork {h : ℕ} (a b c : Triad h) : Triad (h + 1)

namespace Triad

def first : {h : ℕ} → Triad h → List ℕ
  | _, leaf x => [x]
  | _, fork a b c => a.first ++ b.first ++ c.first

def second : {h : ℕ} → Triad h → List ℕ
  | _, leaf x => [x]
  | _, fork a b c => b.second ++ c.second ++ a.second

def third : {h : ℕ} → Triad h → List ℕ
  | _, leaf x => [x]
  | _, fork a b c => c.third ++ a.third ++ b.third

variable {h : ℕ}

theorem length_first (t : Triad h) : t.first.length = 3 ^ h := by
  induction t with
  | leaf => simp [first]
  | fork a b c ha hb hc =>
    simp only [first, List.length_append, ha, hb, hc, pow_succ]
    omega

theorem second_perm (t : Triad h) : t.second.Perm t.first := by
  induction t with
  | leaf => exact .refl _
  | fork a b c ha hb hc =>
    rw [second, first, List.append_assoc a.first]
    exact ((hb.append hc).append ha).trans List.perm_append_comm

theorem third_perm (t : Triad h) : t.third.Perm t.first := by
  induction t with
  | leaf => exact .refl _
  | fork a b c ha hb hc =>
    rw [third, first, List.append_assoc c.third]
    exact (hc.append (ha.append hb)).trans List.perm_append_comm

end Triad

def gain (θ : ℝ) (l : List ℕ) : ℝ :=
  (l.length : ℝ) * θ - l.sum

def peak (θ : ℝ) : List ℕ → ℝ
  | [] => 0
  | x :: xs => max 0 (θ - x + peak θ xs)

variable {θ : ℝ} {a b : List ℕ}

@[simp]
theorem gain_append (θ : ℝ) (a b : List ℕ) :
    gain θ (a ++ b) = gain θ a + gain θ b := by
  simp only [gain, List.length_append, List.sum_append, Nat.cast_add]
  ring

theorem gain_perm (p : a.Perm b) : gain θ a = gain θ b := by
  rw [gain, gain, p.sum_eq, p.length_eq]

theorem peak_attained (θ : ℝ) (l : List ℕ) :
    ∃ u, u <+: l ∧ gain θ u = peak θ l := by
  induction l with
  | nil => exact ⟨[], List.prefix_rfl, by simp [peak, gain]⟩
  | cons x xs ih =>
    obtain ⟨u, ⟨v, hv⟩, hu⟩ := ih
    by_cases hz : θ - x + peak θ xs ≤ 0
    · exact ⟨[], ⟨x :: xs, rfl⟩, by simp [gain, peak, max_eq_left hz]⟩
    refine ⟨x :: u, ⟨v, by simp [hv]⟩, ?_⟩
    rw [peak, max_eq_right (le_of_not_ge hz), ← hu]
    simp only [gain, List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem prefix_le_peak (θ : ℝ) (hp : a <+: b) : gain θ a ≤ peak θ b := by
  obtain ⟨v, rfl⟩ := hp
  induction a with
  | nil =>
    have hz : 0 ≤ peak θ v := by
      cases v with
      | nil => exact le_rfl
      | cons => apply le_max_left
    simpa [gain] using hz
  | cons x xs ih =>
    rw [List.cons_append, peak]
    apply le_max_of_le_right
    simp only [gain, List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith

theorem through (θ : ℝ) (a b c : List ℕ) :
    gain θ a + peak θ b ≤ peak θ (a ++ b ++ c) := by
  obtain ⟨u, ⟨v, hv⟩, hu⟩ := peak_attained θ b
  rw [← hu, ← gain_append]
  exact prefix_le_peak θ ⟨v ++ c, by rw [← hv]; simp only [List.append_assoc]⟩

theorem start_scan (θ : ℝ) (a b c : List ℕ) :
    peak θ a ≤ peak θ (a ++ b ++ c) := by
  simpa [gain, List.append_assoc] using through θ [] a (b ++ c)

theorem end_scan (θ : ℝ) (a b c : List ℕ) :
    gain θ a + gain θ b + peak θ c ≤ peak θ (a ++ b ++ c) := by
  simpa only [gain_append, List.append_nil] using through θ (a ++ b) c []

end
end WeightBlocks
