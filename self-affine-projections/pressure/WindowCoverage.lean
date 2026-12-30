import WindowPaths
import DisjointWindows

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


variable {N n : ℕ} (q : Paths N n)

/-- Use positions counted from the right throughout. -/
def width (i : ℕ) := depth q 0 i + digit q i

def window (i : ℕ) := Ico i (i + width q i)

def jumps (m : ℕ) := (range m).filter fun j => 0 < digit q j

def marks (m : ℕ) := (jumps q m).biUnion (window q)

theorem marked (m x : ℕ) :
    x ∈ marks q m ↔ ∃ i < m, 0 < digit q i ∧ i ≤ x ∧ x < i + width q i := by
  simp only [marks, jumps, mem_biUnion, mem_filter, mem_range, window, mem_Ico]
  constructor
  · rintro ⟨i, ⟨h, a⟩, b⟩
    exact ⟨i, h, a, b⟩
  · rintro ⟨i, h, a, b⟩
    exact ⟨i, ⟨h, a⟩, b⟩

theorem marks_mono {i j : ℕ} (h : i ≤ j) : marks q i ⊆ marks q j := by
  intro x hx
  obtain ⟨a, ha, hax⟩ := (marked q i x).mp hx
  exact (marked q j x).mpr ⟨a, lt_of_lt_of_le ha h, hax⟩

theorem new_mark (m x : ℕ) :
    x ∈ marks q (m + 1) ↔ x ∈ marks q m ∨ (0 < digit q m ∧ x ∈ window q m) := by
  constructor
  · intro hx
    obtain ⟨i, hi, hpos, hix⟩ := (marked q (m+1) x).mp hx
    by_cases he : i = m
    · subst i
      exact Or.inr ⟨hpos, mem_Ico.mpr hix⟩
    exact Or.inl ((marked q m x).mpr ⟨i, by omega, hpos, hix⟩)
  · rintro (h|⟨hp,h⟩)
    · exact marks_mono q (by omega) h
    exact (marked q (m+1) x).mpr ⟨m, by omega, hp, mem_Ico.mp h⟩

theorem frontier (m x : ℕ) (h : m ≤ x) :
    x ∈ marks q m ↔ x < m + depth q 0 m := by
  induction m with
  | zero => simp [marks, jumps, depth]
  | succ m ih =>
    rw [new_mark, ih (by omega), depth]
    simp only [window, mem_Ico, width]
    omega

theorem step_cover (m : ℕ) :
    marks q (m + 1) = marks q m ∪ Ico (m + depth q 0 m) (m + width q m) := by
  ext x
  rw [new_mark, mem_union]
  simp only [window, mem_Ico, width]
  by_cases h : m ≤ x
  · rw [frontier q _ _ h]
    omega
  have h₁ : ¬m + depth q 0 m ≤ x := by omega
  simp [h, h₁]

theorem total_marks (m : ℕ) :
    (marks q m).card = ∑ i ∈ range m, digit q i := by
  induction m with
  | zero => simp [marks, jumps]
  | succ m ih =>
    have hd : Disjoint (marks q m) (Ico (m + depth q 0 m) (m + width q m)) := by
      apply disjoint_left.mpr
      intro x hx hmem
      have h := (mem_Ico.mp hmem).1
      rw [frontier q m x (by omega)] at hx
      omega
    rw [step_cover, card_union_of_disjoint hd, ih, Nat.card_Ico, sum_range_succ, width]
    omega

theorem window_marked {i m : ℕ} (hi : i < m) : window q i ⊆ marks q m := by
  intro x hx
  by_cases h : 0 < digit q i
  · exact (marked q m x).mpr ⟨i, hi, h, mem_Ico.mp hx⟩
  apply marks_mono q (le_of_lt hi)
  simp only [window, mem_Ico, width] at hx
  rw [frontier q i x hx.1]
  omega

theorem within {m : ℕ} (ht : depth q 0 m = 0) : marks q m ⊆ range m := by
  intro x hx
  rw [mem_range]
  by_contra! he
  rw [frontier q m x he, ht, Nat.add_zero] at hx
  omega

theorem paid (m : ℕ) :
    ∃ t ⊆ jumps q m, (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (window q i) (window q j)) ∧
      (∑ i ∈ range m, digit q i) ≤ 3 * ∑ i ∈ t, width q i := by
  rw [← total_marks]
  exact Windows.select id (width q) (jumps q m)

end Scan

end FlagRecovery.Pressure
