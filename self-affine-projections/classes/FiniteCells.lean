import GrowthCost

noncomputable section
namespace FlagRecovery.Density
open Finset

/-! Finite nested partitions. The weights p and q encode the ambient
mass and the mass of the event. In a discretization, part of a final
atom, possibly none or all, may belong to the event. -/

namespace Cells

variable {Ω : Type*}

structure Tree (Ω : Type*) where
  root : Finset Ω
  levels : ℕ → Finset (Finset Ω)
  subset : ∀ n, ∀ Q ∈ levels n, Q ⊆ root
  unique : ∀ n, ∀ x ∈ root, ∃! Q, Q ∈ levels n ∧ x ∈ Q
  nested : ∀ {n m}, n ≤ m → ∀ Q ∈ levels n, ∀ A ∈ levels m,
    ∀ x ∈ A, x ∈ Q → A ⊆ Q
  initial : root ∈ levels 0

namespace Tree

variable (T : Tree Ω)

/-- A test constant on each atom of the given level. -/
def At (n : ℕ) (f : Ω → ℝ) : Prop :=
  ∀ Q ∈ T.levels n, ∀ x ∈ Q, ∀ y ∈ Q, f x = f y

theorem split (n : ℕ) (f : Ω → ℝ) :
    ∑ x ∈ T.root, f x = ∑ Q ∈ T.levels n, ∑ x ∈ Q, f x := by
  classical
  have hQ (Q : Finset Ω) (hq : Q ∈ T.levels n) :
      ∑ x ∈ Q, f x = ∑ x ∈ T.root, if x ∈ Q then f x else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (T.subset n Q hq)]
  rw [sum_congr rfl hQ, sum_comm]
  apply sum_congr rfl
  intro x hx
  obtain ⟨Q, ⟨hq, hxq⟩, hu⟩ := T.unique n x hx
  rw [sum_eq_single_of_mem Q hq, if_pos hxq]
  intro A ha hne
  exact if_neg (fun hxA => hne (hu A ⟨ha, hxA⟩))

variable {T}

theorem At.mono {n m : ℕ} {f : Ω → ℝ} (h : T.At n f) (hnm : n ≤ m) :
    T.At m f := by
  intro A hA x hx y hy
  obtain ⟨Q, ⟨hQ, hxQ⟩, _⟩ := T.unique n x (T.subset m A hA hx)
  exact h Q hQ x hxQ y (T.nested hnm Q hQ A hA x hx hxQ hy)

theorem At.comp {n : ℕ} {f : Ω → ℝ} (h : T.At n f) (g : ℝ → ℝ) :
    T.At n (fun x => g (f x)) := by
  intro Q hq x hx y hy
  exact congrArg g (h Q hq x hx y hy)

theorem At.pair {n : ℕ} {f g : Ω → ℝ} (hf : T.At n f) (hg : T.At n g)
    (u : ℝ → ℝ → ℝ) : T.At n (fun x => u (f x) (g x)) := by
  intro Q hq x hx y hy
  simp only [hf Q hq x hx y hy, hg Q hq x hx y hy]

theorem At.localize {n m : ℕ} {Q : Finset Ω} {f : Ω → ℝ} (h : T.At m f)
    (hnm : n ≤ m) (hQ : Q ∈ T.levels n) [DecidableEq Ω] :
    T.At m (fun x => if x ∈ Q then f x else 0) := by
  intro A hA x hx y hy
  have hi : x ∈ Q ↔ y ∈ Q :=
    ⟨fun h' => T.nested hnm Q hQ A hA x hx h' hy, fun h' => T.nested hnm Q hQ A hA y hy h' hx⟩
  simp only [hi, h A hA x hx y hy]

end Tree

structure Law (T : Tree Ω) (p q : Ω → ℝ) (X : Ω → ℕ → ℝ) : Prop where
  ambient : ∀ x ∈ T.root, 0 < p x
  event : ∀ x ∈ T.root, 0 ≤ q x
  dominated : ∀ x ∈ T.root, q x ≤ p x
  constant : ∀ n, T.At n (fun x => X x n)
  balance : ∀ n, ∀ Q ∈ T.levels n, ∀ x ∈ Q,
    ∑ y ∈ Q, q y = (∑ y ∈ Q, p y) * X x n

end Cells
end FlagRecovery.Density
