import ConditionalLists
import Mathlib.Tactic.Linarith

/-!
Condition on arbitrary side information C. Read an entire array of
affine products successively, with the true prefix already supplied.
The final bound is unconditional on every data-dependent test.
-/

noncomputable section
namespace FlagRecovery.Block
open Finset PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open scoped Classical

variable {Ω K A L R : Type*} [Fintype Ω] (μ : Law Ω)

theorem one_letter (key : Ω → K) (f : Ω → A) (linear : A → L) :
    CE μ key f = CE μ key (linear ∘ f) +
      CE μ (finer key (linear ∘ f)) f := by
  rw [← CE_chain]
  unfold CE
  congr 1
  refine μ.H_congr ?_
  intro x y
  simp only [finer, Function.comp_apply, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1,congrArg linear h.2,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

def records (f : ℕ → Ω → A) : ℕ → Ω → List A
  | 0, _ => []
  | i+1, x => f i x :: records f i x

variable (key : Ω → K) (product : Ω → R) (f : ℕ → Ω → A)

theorem list_chain (n : ℕ) :
    CE μ key (records f n) =
      ∑ i ∈ range n, CE μ (finer key (records f i)) (f i) := by
  induction n with
  | zero =>
    rw [sum_range_zero]
    exact CE_zero μ _ _ fun _ _ _ => rfl
  | succ i ih =>
    rw [sum_range_succ, ← ih, ← CE_chain]
    unfold CE
    congr 1
    refine μ.H_congr ?_
    intro x y
    simp only [records, List.cons.injEq, finer, Prod.mk.injEq, and_comm]

theorem remaining (g : Ω → A) :
    CE μ key g ≤ μ.H product + CE μ (finer key product) g := by
  have incl := CE_mono μ key g (finer product g) (fun _ _ _ e => (Prod.mk.inj e).2)
  rw [CE_chain] at incl
  exact incl.trans (add_le_add (CE_le _ _ _) le_rfl)

def stage (i : ℕ) := finer (finer key product) (records f i)

/-- A lower bound for entropy of the product, given any two
valid estimates for reading each successive map. -/
theorem retained (linear : A → L) (n : ℕ)
    {a b : ℕ → ℝ}
    (first : ∀ i ∈ range n, CE μ (stage key product f i) (linear ∘ f i) ≤ a i)
    (second : ∀ i ∈ range n,
      CE μ (finer (stage key product f i) (linear ∘ f i)) (f i) ≤ b i) :
    CE μ key (records f n) - (∑ i ∈ range n, a i) - (∑ i ∈ range n, b i)
    ≤ μ.H product := by
  have m := remaining μ key product (records f n)
  rw [list_chain μ (finer key product)] at m
  have tot : (∑ i ∈ range n, CE μ (stage key product f i) (f i)) ≤
      (∑ i ∈ range n, a i) + ∑ i ∈ range n, b i := by
    rw [← sum_add_distrib]
    refine sum_le_sum ?_
    intro i hi
    rw [one_letter μ _ _ linear]
    exact add_le_add (first i hi) (second i hi)
  unfold stage at tot
  linarith only [tot, m]

omit [Fintype Ω] in
theorem reads_prefix {i : ℕ} {x y : Ω} (e : stage key product f i x =
    stage key product f i y) :
    key x = key y ∧ product x = product y ∧ ∀ j, j < i → f j x = f j y := by
  have first := Prod.mk.inj (Prod.mk.inj e).1
  refine ⟨first.1,first.2,?_⟩
  have same : records f i x = records f i y := (Prod.mk.inj e).2
  clear e
  induction i with
  | zero => intro j hj; exact (Nat.not_lt_zero _ hj).elim
  | succ i ih =>
    rw [records,records] at same
    obtain ⟨last,prev⟩ := List.cons.inj same
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · exact ih prev j lt
    exact last

end FlagRecovery.Block
