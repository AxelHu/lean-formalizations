import PathCosts
import WindowCoverage
import SelectedProduct

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {Ω C R : Type*} [Fintype Ω] [NormedField R]
variable {P : Law Ω} {letter : Ω → ℕ → C} {L : Rates} {N n l : ℕ}
variable {w : Ω → ℕ → ℕ → R}

/-- The weights use absolute positions from the left. The random inputs to
    this particular block are indexed from the right. No conditions on
    weights of longer windows are needed. -/
structure Rule (L : Rates) (P : Law Ω) (letter : Ω → ℕ → C)
    (w : Ω → ℕ → ℕ → R) (l n : ℕ) : Prop where
  base : ∀ x j, j < n → w x (l+j) 0 = 1
  reads : ∀ i b, i < n → i + b ≤ n →
    Reads letter (Ico i (i+b)) (fun x => w x (l+(n-1-i)) b)
  sup : ∀ x i b, i < n → i + b ≤ n → ‖w x (l+(n-1-i)) b‖ ≤ L.H
  change : ∀ x i b, i+b < n →
    ‖w x (l+(n-1-i)) (b+1) - w x (l+(n-1-i)) b‖ ≤ L.u
  memory : ∀ i b, i+b < n →
    l1 P (fun x => w x (l+(n-1-i)) (b+1) - w x (l+(n-1-i)) b)
      ≤ L.u * L.r ^ (3 * (b+1))

def factor (w : Ω → ℕ → ℕ → R) (l : ℕ) (q : Paths N n) (i : ℕ) (x : Ω) :=
  step (w x) (l+(n-1-i)) (depth q 0 i) (digit q i)

omit [Fintype Ω] [NormedField R] in
theorem fits (q : Paths N n) {i : ℕ} (hi : i < n) (ht : depth q 0 n = 0) :
    i + width q i ≤ n := by
  by_contra! h
  have hn : n ∈ window q i := mem_Ico.mpr ⟨hi.le,h⟩
  exact (lt_irrefl n) (mem_range.mp (within q ht (window_marked q hi hn)))

variable (hw : Rule L P letter w l n)
include hw

theorem factor_reads (q : Paths N n) {i : ℕ} (hi : i < n) (ht : depth q 0 n = 0) :
    Reads letter (window q i) (factor w l q i) := by
  have bound := fits q hi ht
  intro x y h
  have eq (b : ℕ) (hb : b ≤ width q i) : w x (l+(n-1-i)) b = w y (l+(n-1-i)) b := by
    apply hw.reads i b hi (by omega) x y
    intro j hj
    apply h
    rw [window, mem_Ico]
    rw [mem_Ico] at hj
    omega
  unfold factor
  unfold width at *
  cases hd : digit q i with
  | zero => rw [step, step, eq _ (by omega)]
  | succ d => rw [step, step, eq _ (by omega), eq (depth q 0 i + d) (by omega)]

theorem factor_sup (q : Paths N n) {i : ℕ} (hi : i < n) (ht : depth q 0 n = 0) (x : Ω) :
    ‖factor w l q i x‖ ≤ L.charge (digit q i) := by
  have bound := fits q hi ht
  unfold width at bound
  unfold factor
  cases hd : digit q i with
  | zero =>
    rw [step, Rates.charge, if_pos rfl]
    exact hw.sup _ _ _ hi (by omega)
  | succ d =>
    rw [step, Rates.charge, if_neg (Nat.succ_ne_zero _)]
    exact hw.change x i _ (by omega)

theorem factor_mean (q : Paths N n) {i : ℕ} (hi : i ∈ jumps q n) (ht : depth q 0 n = 0) :
    l1 P (factor w l q i) ≤ L.charge (digit q i) * L.r ^ (3 * width q i) := by
  obtain ⟨hi,hpos⟩ := mem_filter.mp hi
  have bound := fits q (mem_range.mp hi) ht
  unfold width at *
  unfold factor
  cases hd : digit q i with
  | zero => omega
  | succ d =>
    simp only [step, Rates.charge, Nat.succ_ne_zero, if_false, ← Nat.add_assoc]
    exact hw.memory i _ (by omega)

end Scan

end FlagRecovery.Pressure
